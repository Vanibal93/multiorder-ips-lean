module
public import MultiOrder.Sound

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

variable {A G E : Type} {B S k : ℕ}
    {w : E → Bin (Node A G)} {p : Node A G → Grid B S}

/-- All auxiliary bits outside the grid are constants, independent of y. -/
def assign (σ : Fin (k+1) ≃ Grid B S) (hp : Legal p) (hw : SimpleWire w)
    (y : Node A G → Prop) : Phys A G B S k → Prop :=
  Sum.elim (fill p y) <|
  Sum.elim (fun (a,i) => p a = i) <|
  Sum.elim (fun (a,j) => runOr (fun i => p a = σ i) j) (fun d => ∃ e, live hp hw e = d)

variable (σ : Fin (k+1) ≃ Grid B S) (hp : Legal p) (hw : SimpleWire w)

lemma live_body (e : E) (y : Node A G → Prop) :
    hits (assign σ hp hw y) (body (live hp hw e)) ↔ hit2 y (w e) := by
  have hf : assign σ hp hw y (flag (live hp hw e)) := ⟨e,rfl⟩
  simp only [body,hits_cons,hits_nil,or_false,neg_test,hf,not_true_eq_false,false_or]
  change (test (fill p y) (p (w e).1.1,(w e).1.2) ∨
    test (fill p y) (p (w e).2.1,(w e).2.2)) ↔ _
  simp only [test,hit2,fill_at hp]

lemma triggers_hold (e : E) (ij : Dist (Grid B S)) (y : Node A G → Prop) :
    hits (assign σ hp hw y) (trigger (w e) ij) := by
  simp only [trigger,hits_cons,neg_test,pos_test,hits_nil,or_false]
  change ¬p (w e).1.1 = ij.val.1 ∨ ¬p (w e).2.1 = ij.val.2 ∨
    ∃ e', live hp hw e' = addr (w e) ij
  by_cases a : p (w e).1.1 = ij.val.1
  · by_cases b : p (w e).2.1 = ij.val.2
    · exact .inr (.inr ⟨e,Prod.ext (Subtype.ext (Prod.ext a b)) rfl⟩)
    exact .inr (.inl b)
  exact .inl a

lemma port_hits (g : G) (t : Pick (Fin 3) 2) (v : BadPair B S) (y : Node A G → Prop) :
    hits (assign σ hp hw y) (portRow g t v) := by
  simp only [portRow,both,hits_cons,neg_test,hits_nil,or_false]
  let a := (Sum.inr (g,pairAt t 0) : Node A G)
  let b := (Sum.inr (g,pairAt t 1) : Node A G)
  change p a ≠ (exclude v).1 ∨ p b ≠ (exclude v).2
  by_contra! h
  rcases v with i|⟨d,l,r⟩
  · exact pair_ne t (congrArg Prod.snd (Sum.inr.inj (hp.inj (h.1.trans h.2.symm))))
  · have same := (hp.block a b).mpr rfl
    rw [h.1,h.2] at same
    exact d.property same

variable [Fintype A] [Fintype G]
lemma rep_hits (t : Pick (A ⊕ G) 2) (i : Fin B) (j l : Fin S) (y : Node A G → Prop) :
    hits (assign σ hp hw y) (repRow t i j l) := by
  simp only [repRow,both,hits_cons,neg_test,hits_nil,or_false]
  change p (rep (pairAt t 0)) ≠ (i,j) ∨ p (rep (pairAt t 1)) ≠ (i,l)
  by_contra! h
  apply pair_ne t
  simpa using (hp.block (rep (pairAt t 0)) (rep (pairAt t 1))).mp
    (by rw [h.1,h.2])

def bodyIndex (d : Flag B S) : Index A G E B S k :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl d))))))

/-- The active indices are distinct even before the signs are included. -/
theorem exact_pinning :
    (∀ e y, hits (assign σ hp hw y) (physical σ w (bodyIndex (live hp hw e))) ↔
      hit2 y (w e)) ∧
    ∀ i, (∀ y, (∀ g, triple y g) → hits (assign σ hp hw y) (physical σ w i)) ∨
      ∃ e, i = bodyIndex (live hp hw e) := by
  refine ⟨live_body σ hp hw,?_⟩
  intro i
  rcases i with ⟨i,t⟩|⟨a,t⟩|⟨a,j,t⟩|a|⟨g,t,v⟩|⟨t,i,j,l⟩|d|⟨e,ij⟩
  · exact .inl fun y h => (trip_hits _ i t).mpr (blocks_complete hp h i t)
  · left
    intro y _
    change hits (assign σ hp hw y) (both (sel a (pairAt t 0)) (sel a (pairAt t 1)))
    simp only [both,hits_cons,hits_nil,or_false,neg_test]
    change p a ≠ pairAt t 0 ∨ p a ≠ pairAt t 1
    by_contra! h
    exact pair_ne t (h.1.symm.trans h.2)
  · exact .inl fun y _ => (next_spec σ (assign σ hp hw y) a).mpr rfl j t
  · exact .inl fun y _ => (end_spec σ (assign σ hp hw y) a rfl).mpr ⟨p a,rfl⟩
  · exact .inl fun y _ => port_hits σ hp hw g t v y
  · exact .inl fun y _ => rep_hits σ hp hw t i j l y
  · by_cases h : ∃ e, live hp hw e = d
    · obtain ⟨e,rfl⟩ := h
      exact .inr ⟨e,rfl⟩
    · left
      intro y _
      change hits (assign σ hp hw y) (body d)
      rw [body,hits_cons,neg_test]
      exact .inl h
  · exact .inl fun y _ => triggers_hold σ hp hw e ij y

/-- Formal renaming onto initial segments for polynomial certificates. -/
def renameRow {Z : Type} {M : ℕ} (ι : Z ≃ Fin M) (c : Row Z) : Row (Fin M) :=
  c.map fun l => (ι l.1,l.2)
lemma rename_hits {Z : Type} {M : ℕ} (ι : Z ≃ Fin M) (x : Fin M → Prop) (c : Row Z) :
    hits x (renameRow ι c) ↔ hits (x ∘ ι) c := by
  simp only [hits,renameRow,List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,⟨a,ha,rfl⟩,h⟩

variable {M P : ℕ} (ι : Phys A G B S k ≃ Fin M) (ρ : Fin P ≃ Index A G E B S k)
def printed (σ : Fin (k+1) ≃ Grid B S) (w : E → Bin (Node A G))
    (ι : Phys A G B S k ≃ Fin M) (ρ : Fin P ≃ Index A G E B S k) :
    Fin P → Row (Fin M) := fun i => renameRow ι (physical σ w (ρ i))

def evalPin (ι : Phys A G B S k ≃ Fin M) (z : Phys A G B S k → Prop) (i : Fin M) :=
  ind (z (ι.symm i))

lemma eval_printed (z : Phys A G B S k → Prop) (i : Fin P) :
    MvPolynomial.eval (evalPin ι z) (clausePoly (printed σ w ι ρ i)) =
      ind (¬hits z (physical σ w (ρ i))) := by
  change MvPolynomial.eval (fun j => ind ((z ∘ ι.symm) j)) _ = _
  rw [eval_clause,printed,rename_hits]
  simp [Function.comp_def]

include hw in
lemma printed_unsat (h : ¬ ∃ y : Node A G → Prop, (∀ g, triple y g) ∧ ∀ e, hit2 y (w e)) :
    Refuted (printed σ w ι ρ) := by
  rintro ⟨x,hx⟩
  apply h
  apply physical_sound σ hw (x ∘ ι)
  intro i
  have e := hx (ρ.symm i)
  rwa [printed,rename_hits,Equiv.apply_symm_apply] at e

lemma printed_width (w : E → Bin (Node A G)) : Width3 (printed σ w ι ρ) := by
  intro i
  simpa only [printed,renameRow,List.length_map] using physical_width σ w (ρ i)

end MultiOrder.Lift
end
end
