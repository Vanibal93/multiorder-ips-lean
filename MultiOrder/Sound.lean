module
public import MultiOrder.Physical

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

variable {A G E : Type} {B S k : ℕ}

def first (z : Node A G → Grid B S) (w : E → Bin (Node A G))
    (e : E) := (z (w e).1.1, z (w e).2.1)
structure SimpleWire (w : E → Bin (Node A G)) : Prop where
  distinct : ∀ e, (w e).1.1 ≠ (w e).2.1
  unique : Function.Injective (fun e => ((w e).1.1,(w e).2.1))

variable {w : E → Bin (Node A G)} {p : Node A G → Grid B S}

lemma active_injective (hp : Legal p) (hw : SimpleWire w) :
    Function.Injective (first p w) := by
  intro a b e
  exact hw.unique (Prod.ext (hp.inj (congrArg Prod.fst e)) (hp.inj (congrArg Prod.snd e)))

def live (hp : Legal p) (hw : SimpleWire w) (e : E) : Flag B S :=
  addr (w e) ⟨first p w e, fun h => hw.distinct e (hp.inj h)⟩

lemma live_injective (hp : Legal p) (hw : SimpleWire w) :
    Function.Injective (live hp hw) :=
  fun _ _ e => active_injective hp hw (congrArg (fun a : Flag B S => a.1.val) e)

lemma next_spec (σ : Fin (k+1) ≃ Grid B S) (x : Phys A G B S k → Prop) (a : Node A G) :
    (∀ j t, hits x (nextRow σ a j t)) ↔
      x ∘ aux a = runOr (x ∘ rowInputs σ a) := by
  simp only [nextRow,or_hits,before_apply]
  constructor
  · exact fun h => run_unique _ _ h
  · intro h j
    change (x ∘ aux a) j ↔ prev (x ∘ rowInputs σ a) (x ∘ aux a) j ∨
      (x ∘ rowInputs σ a) j.succ
    rw [h,run_rule]

lemma end_spec (σ : Fin (k+1) ≃ Grid B S) (x : Phys A G B S k → Prop) (a : Node A G)
    (h : x ∘ aux a = runOr (x ∘ rowInputs σ a)) :
    hits x (endRow σ a) ↔ ∃ i, x (sel a i) := by
  simp only [endRow,hits_cons,hits_nil,or_false,pos_test,final_apply,h]
  rw [show finalVar (x ∘ rowInputs σ a) (runOr (x ∘ rowInputs σ a)) =
    lastOr (x ∘ rowInputs σ a) (runOr (x ∘ rowInputs σ a)) from rfl,last_run]
  exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩,fun ⟨i,hi⟩ => ⟨σ.symm i,by simpa [rowInputs]⟩⟩

lemma port_sound (x : Phys A G B S k → Prop) (chosen : ∀ a, x (sel a (p a)))
    (h : ∀ g t v, hits x (portRow g t v)) (g : G) (i j : Fin 3) (ne : i ≠ j) :
    p (.inr (g,i)) ≠ p (.inr (g,j)) ∧ (p (.inr (g,i))).1 = (p (.inr (g,j))).1 := by
  have hh (t : Pick (Fin 3) 2) :
      let a : Node A G := .inr (g,pairAt t 0)
      let b : Node A G := .inr (g,pairAt t 1)
      p a ≠ p b ∧ (p a).1 = (p b).1 := by
    intro a b
    have ban (z : BadPair B S) (l : (exclude z).1 = p a) (r : (exclude z).2 = p b) :
        False := by
      have hh' := h g t z
      change hits x (both (sel a (exclude z).1) (sel b (exclude z).2)) at hh'
      simp [both,l,r,chosen] at hh'
    exact ⟨fun e => ban (.inl (p a)) rfl e, by
      by_contra e
      exact ban (.inr (⟨((p a).1,(p b).1),e⟩,(p a).2,(p b).2)) rfl rfl⟩
  obtain ⟨t,h1|h1⟩ := pair_cases ne
  · simpa only [h1.1,h1.2] using hh t
  · have hr := hh t
    simp only [h1.1,h1.2] at hr
    exact ⟨hr.1.symm,hr.2.symm⟩

variable [Fintype A] [Fintype G]
lemma legal_of_rows (x : Phys A G B S k → Prop) (chosen : ∀ a, x (sel a (p a)))
    (h : ∀ g t v, hits x (portRow g t v)) (r : ∀ t i j l, hits x (repRow t i j l)) :
    Legal p := by
  have pc := port_sound x chosen h
  have same (a : Node A G) : (p a).1 = (p (rep (owner a))).1 := by
    rcases a with a|⟨g,i⟩
    · rfl
    by_cases he : i = 0
    · subst i; rfl
    exact (pc g i 0 he).2
  have reps (t : Pick (A ⊕ G) 2) :
      (p (rep (pairAt t 0))).1 ≠ (p (rep (pairAt t 1))).1 := by
    intro e
    let a := rep (pairAt t 0)
    let b := rep (pairAt t 1)
    have hh := r t (p a).1 (p a).2 (p b).2
    have eq : ((p a).1,(p b).2) = p b := Prod.ext e rfl
    change hits x (both (sel a (p a)) (sel b ((p a).1,(p b).2))) at hh
    rw [eq] at hh
    simp [both,chosen] at hh
  have inj : Function.Injective (fun u => (p (rep u)).1) := by
    intro i j e
    by_contra ne
    obtain ⟨t,h1|h1⟩ := pair_cases ne
    · exact reps t (by rw [h1.1,h1.2]; exact e)
    · exact reps t (by rw [h1.1,h1.2]; exact e.symm)
  have blk (a b) : (p a).1 = (p b).1 ↔ owner a = owner b := by
    rw [same a,same b]
    exact inj.eq_iff
  refine ⟨?_,blk⟩
  intro a b e
  have hh := (blk a b).mp (congrArg Prod.fst e)
  rcases a with a|⟨g,i⟩ <;> rcases b with b|⟨g',j⟩ <;> simp [owner] at hh ⊢
  · exact hh
  · subst g'
    exact ⟨rfl,by by_contra ne; exact (pc g i j ne).1 e⟩

theorem physical_sound (σ : Fin (k+1) ≃ Grid B S) (hw : SimpleWire w)
    (x : Phys A G B S k → Prop) (hx : ∀ i, hits x (physical σ w i)) :
    ∃ y : Node A G → Prop, (∀ g, triple y g) ∧ ∀ e, hit2 y (w e) := by
  obtain ⟨hb,_,hn,hl,hp,hr,hf,ht⟩ := (families σ w).mp hx
  have ch (a) := (end_spec σ x a ((next_spec σ x a).mp (hn a))).mp (hl a)
  choose p cp using ch
  have leg := legal_of_rows x cp hp hr
  refine ⟨fun a => x (.inl (p a)),blocks_sound leg (z := fun z => x (.inl z))
    (fun i t => (trip_hits x i t).mp (hb i t)),?_⟩
  intro e
  let d := live leg hw e
  have hf' : x (flag d) := by
    have he := ht e d.1
    change hits x [(sel (w e).1.1 (p (w e).1.1),false),
      (sel (w e).2.1 (p (w e).2.1),false),(flag d,true)] at he
    simpa [cp] using he
  have body' := hf d
  simp only [body,hits_cons,neg_test,hits_nil,or_false, hf', not_true_eq_false,false_or] at body'
  exact body'

end MultiOrder.Lift
end
end
