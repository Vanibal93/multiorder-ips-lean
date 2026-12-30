module
public import MultiOrder.Cells

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

namespace Base
variable {n m b : ℕ} (v : Base n m b)

def refBits (c : v.Cell) (s : Bool) := if s then c.val.2.2 else c.val.2.1
def source (c : v.Cell) (s : Bool) (j : Fin (steps b+1)) : Lit v.Single :=
  (.inl (s,v.key c.val.1 j), !(v.refBits c s j))
def output (c : v.Cell) (s : Bool) (j : Fin (steps b)) : Lit v.Single :=
  (.inr (c,s,j),true)
def arg (a : v.Gate) (t : Bool) : Lit v.Single :=
  let c := a.1
  let s := a.2.1
  let j := a.2.2
  if t then v.source c s j.succ else before (v.source c s) (v.output c s) j
def finalGate (c : v.Cell) (s : Bool) : v.Gate :=
  (c,s,⟨steps b-1,by have := v.steps_pos; omega⟩)
def tag : v.Single → Bool := Sum.elim Prod.fst (fun g => g.2.1)
def net : Net (Input n b) v.Gate v.Cell := ⟨v.arg,v.finalGate,v.tag⟩

lemma good : v.net.Good := by
  constructor
  · rintro ⟨c,s,j⟩
    change (before (v.source c s) (v.output c s) j).1 ≠ (v.source c s j.succ).1
    unfold before
    split
    · intro e
      have h := v.key_inj c.val.1 (congrArg Prod.snd (Sum.inl.inj e))
      exact Fin.succ_ne_zero j h.symm
    · simp [source,output]
  · rintro ⟨c,s,j⟩ t
    cases t
    · change (before (v.source c s) (v.output c s) j).1 ≠ .inr (c,s,j)
      unfold before
      split
      · simp [source]
      · intro e
        have h := congrArg (fun a : v.Gate => a.2.2.val) (Sum.inr.inj e)
        change j.val-1 = j.val at h
        omega
    · simp [net,arg,source]
  · rintro ⟨c,s,j⟩ t
    cases t
    · change v.tag (before (v.source c s) (v.output c s) j).1 = s
      unfold before
      split <;> rfl
    · rfl
  · intros; rfl
  · exact fun _ _ e => congrArg Prod.fst e

def disagrees (z : Input n b → Prop) (c : v.Cell) (s : Bool) (j : Fin (steps b+1)) :=
  if !(v.refBits c s j) then z (s,v.key c.val.1 j) else ¬z (s,v.key c.val.1 j)
def built (z : Input n b → Prop) : v.Single → Prop :=
  Sum.elim z (fun (c,s,j) => runOr (v.disagrees z c s) j)

lemma compute_iff (z : v.Single → Prop) (c : v.Cell) (s : Bool) (j : Fin (steps b)) :
    (test z (v.net.arg (c,s,j) false) ∨ test z (v.net.arg (c,s,j) true)) ↔
    prev (v.disagrees (z ∘ Sum.inl) c s) (fun l => z (.inr (c,s,l))) j ∨
      v.disagrees (z ∘ Sum.inl) c s j.succ := by
  change (test z (before (v.source c s) (v.output c s) j) ∨ _) ↔ _
  unfold before prev
  split <;> rfl

lemma computes (z : Input n b → Prop) : v.net.computes (v.built z) := by
  rintro ⟨c,s,j⟩
  rw [v.compute_iff]
  exact run_rule (v.disagrees z c s) j

lemma final_eq (z : v.Single → Prop) (hz : v.net.computes z) (c : v.Cell) (s : Bool) :
    z (.inr (v.finalGate c s)) ↔ ∃ j, v.disagrees (z ∘ Sum.inl) c s j := by
  let y := v.disagrees (z ∘ Sum.inl) c s
  let o := fun j => z (.inr (c,s,j))
  have h : o = runOr y := run_unique _ _
    (fun j => (hz (c,s,j)).trans (v.compute_iff z c s j))
  have e : z (.inr (v.finalGate c s)) = lastOr y o := by
    rw [lastOr,dite_eq_left v.steps_pos]; rfl
  rw [e,h]
  exact last_run y

lemma differs (x y : Data n b) (c : v.Cell) (s : Bool) (j : Fin (steps b+1)) :
    v.disagrees (data x y) c s j ↔
      v.pat c.val.1 (word x y s) j ≠ v.refBits c s j := by
  change (if !(v.refBits c s j) then v.pat c.val.1 (word x y s) j = true
    else ¬v.pat c.val.1 (word x y s) j = true) ↔ _
  cases v.refBits c s j <;> cases v.pat c.val.1 (word x y s) j <;> decide

lemma final_pat (z : v.Single → Prop) (hz : v.net.computes z)
    {x y : Data n b} (he : z ∘ Sum.inl = data x y) (c : v.Cell) (s : Bool) :
    z (.inr (v.finalGate c s)) ↔ v.pat c.val.1 (word x y s) ≠ v.refBits c s := by
  rw [v.final_eq z hz c s,he]
  simp only [v.differs,Function.ne_iff]

lemma final_clause (z : v.Single → Prop) (hz : v.net.computes z)
    {x y : Data n b} (he : z ∘ Sum.inl = data x y) (c : v.Cell) :
    Lift.ind (¬(z (.inr (v.finalGate c false)) ∨ z (.inr (v.finalGate c true)))) =
      v.mask c x y := by
  rw [v.final_pat z hz he, v.final_pat z hz he]
  simp [word,refBits,mask]

lemma virtual_unsat (hu : Unsat v.F) :
    ¬∃ y : Node v.Single v.Gate → Prop, (∀ g, triple y g) ∧ ∀ e, hit2 y (v.net.wire e) := by
  rintro ⟨a,ht,hw⟩
  let z := fun j => a (.inl j)
  obtain ⟨hz,hc⟩ := v.net.sound a ht hw
  let x := decode (z ∘ Sum.inl) false
  let y := decode (z ∘ Sum.inl) true
  have he : z ∘ Sum.inl = data x y := (decode_all _).symm
  apply hu
  refine ⟨eqBits x y,fun i => ?_⟩
  rw [falsity_eq _ (v.ordinary i)]
  split
  · rename_i h
    obtain ⟨c,h1⟩ := v.covered x y i h
    have h2 := v.final_clause z hz he c
    have h3 : z (.inr (v.finalGate c false)) ∨ z (.inr (v.finalGate c true)) := hc c
    rw [ind_false (not_not.mpr h3),h1] at h2
    exact (zero_ne_one h2).elim
  · rfl

def values (x y : Data n b) := v.net.extend (v.built (data x y))
lemma values_local : Local v.net.side v.values := by
  apply v.net.extend_local v.good (fun x y => v.built (data x y))
  rintro (⟨s,i,l⟩|⟨c,s,j⟩) x y x' y' he
  · change (if s then y = y' else x = x') at he
    change data x y _ ↔ data x' y' _
    cases s <;> simp [data,word] at he ⊢ <;> rw [he]
  · change (if s then y = y' else x = x') at he
    have e : v.disagrees (data x y) c s = v.disagrees (data x' y') c s := by
      funext a
      apply propext
      rw [v.differs,v.differs]
      cases s <;> simp [word] at he ⊢ <;> rw [he]
    change runOr (v.disagrees (data x y) c s) j ↔ runOr (v.disagrees (data x' y') c s) j
    rw [e]

lemma values_cross (c : v.Cell) (x y : Data n b) :
    Lift.ind (¬hit2 (v.values x y) (v.net.wire (cross v.Gate v.Cell c))) = v.mask c x y :=
  v.final_clause _ (v.computes (data x y)) rfl c

end Base

end MultiOrder.Lift
end
end
