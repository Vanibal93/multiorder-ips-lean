module
public import MultiOrder.Pinning

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

variable {A G E I H X : Type} {n m M P u T B S k : ℕ}
    {w : E → Bin (Node A G)}

def Local (side : A ⊕ G → Bool) (Y : X → X → Node A G → Prop) : Prop :=
  ∀ a x y x' y', (if side (owner a) then y = y' else x = x') → (Y x y a ↔ Y x' y' a)

def slotsIn (ι : Phys A G B S k ≃ Fin M) : Grid B S ↪ Fin M :=
  ⟨fun a => ι (.inl a),fun _ _ h => Sum.inl.inj (ι.injective h)⟩

lemma same_at {p : Node A G → Grid B S} (σ : Fin (k+1) ≃ Grid B S)
    (hp : Legal p) (hw : SimpleWire w) (ι : Phys A G B S k ≃ Fin M)
    {i : Fin M} {x y : Node A G → Prop}
    (h : ∀ a, slotsIn ι (p a) = i → (x a ↔ y a)) :
    evalPin ι (assign σ hp hw x) i = evalPin ι (assign σ hp hw y) i := by
  obtain ⟨i,rfl⟩ := ι.surjective i
  simp only [evalPin,Equiv.symm_apply_apply]
  rcases i with i|i|i|i
  · apply congrArg Lift.ind
    apply propext
    change fill p x i ↔ fill p y i
    exact forall_congr' fun a => forall_congr' fun ha => h a (by rw [ha]; rfl)
  all_goals rfl

abbrev PH (A G : Type) (u T k : ℕ) := Phys A G (u*2^T) (3*2^T) k

lemma respects_pin {p : Node A G → Slots u T} {side : A ⊕ G → Bool} {l r : Selection u T}
    (σ : Fin (k+1) ≃ Slots u T) (hp : Legal p) (hw : SimpleWire w)
    (ι : PH A G u T k ≃ Fin M) (onS : OnSides side l r p)
    {Y : X → X → Node A G → Prop} (hY : Local side Y) :
    Respects (slotsIn ι) l r (fun x y => evalPin ι (assign σ hp hw (Y x y))) := by
  constructor
  · intro i hi y x x'
    apply same_at
    intro a ha
    apply hY
    have h := onS a
    split at h
    · simp [*]
    · exact (hi ⟨p a,h,ha⟩).elim
  · intro i hi x y y'
    apply same_at
    intro a ha
    apply hY
    have h := onS a
    split at h
    · exact (hi ⟨p a,h,ha⟩).elim
    · simp [*]

/-- A precise cell-indexed form of the interface. It includes zero Boolean
axioms and covers every pair of selections, before any order family is chosen. -/
def Exact (slot : Slots u T ↪ Fin M) (f : Fin P → Row (Fin M)) (mask : I → X → X → K) :
    Prop :=
  ∀ l r : Selection u T, l.Size u 3 → r.Size u 3 → Disjoint l.blocks r.blocks →
    ∃ (Φ : X → X → Fin M → K) (index : I ↪ Fin P),
      Respects slot l r Φ ∧
      (∀ c, evalTable Φ (clausePoly (f (index c))) = mask c) ∧
      (∀ i, i ∉ Set.range index → evalTable Φ (clausePoly (f i)) = 0) ∧
      ∀ x y j, MvPolynomial.eval (Φ x y) (boolAx j) = 0

lemma Exact.realizes [DecidableEq H] {F : CNF n m} {slot : Slots u T ↪ Fin M}
    {f : Fin P → Row (Fin M)} {mask : I → Word n H → Word n H → K}
    (h : Exact slot f mask) (hm : ∀ i, CellOrZero F (mask i)) :
    Realizes H F slot (clausePoly ∘ f) := by
  intro l r hl hr dis
  obtain ⟨Φ,z,hp,hz,ho,_⟩ := h l r hl hr dis
  refine ⟨Φ,hp,fun i => ?_⟩
  by_cases hi : i ∈ Set.range z
  · obtain ⟨c,rfl⟩ := hi
    rw [Function.comp_apply,hz]; exact hm c
  exact .inl (ho i hi)

variable [Fintype A] [Fintype G]
lemma body_index_inj : Function.Injective
    (bodyIndex : Flag B S → Index A G E B S k) := by
  intro a b h
  simpa [bodyIndex] using h

theorem exact_evaluation (σ : Fin (k+1) ≃ Slots u T) (hw : SimpleWire w)
    (ι : PH A G u T k ≃ Fin M) (ρ : Fin P ≃ Index A G E (u*2^T) (3*2^T) k)
    (hu : Fintype.card (A ⊕ G) = u) {side : A ⊕ G → Bool}
    {Y : X → X → Node A G → Prop} (hY : Local side Y) (ht : ∀ x y g, triple (Y x y) g)
    (cross : I ↪ E) (mask : I → X → X → K)
    (hc : ∀ c x y, Lift.ind (¬hit2 (Y x y) (w (cross c))) = mask c x y)
    (hn : ∀ e, e ∉ Set.range cross → ∀ x y, hit2 (Y x y) (w e)) :
    Exact (slotsIn ι) (printed σ w ι ρ) mask := by
  intro l r hl hr dis
  obtain ⟨p,hp,hs⟩ := placement hu side l r hl hr dis
  let Φ := fun x y => evalPin ι (assign σ hp hw (Y x y))
  let ix : I ↪ Fin P :=
    ⟨fun c => ρ.symm (bodyIndex (live hp hw (cross c))),
      fun _ _ e => cross.injective (live_injective hp hw (body_index_inj (ρ.symm.injective e)))⟩
  have e (i : Fin P) (x y : X) :
      evalTable Φ (clausePoly (printed σ w ι ρ i)) x y =
        Lift.ind (¬hits (assign σ hp hw (Y x y)) (physical σ w (ρ i))) :=
    eval_printed σ ι ρ _ _
  obtain ⟨h1,h2⟩ := exact_pinning σ hp hw
  refine ⟨Φ,ix,respects_pin σ hp hw ι hs hY,?_,?_,fun _ _ _ => bool_zero _ _⟩
  · intro c
    funext x y
    rw [e,show ρ (ix c) = bodyIndex (live hp hw (cross c)) from ρ.apply_symm_apply _,h1,hc]
  · intro i hi
    funext x y
    rw [e]
    apply ind_false
    apply not_not.mpr
    rcases h2 (ρ i) with h|⟨a,ha⟩
    · exact h _ (ht x y)
    rw [ha,h1]
    apply hn
    rintro ⟨c,rfl⟩
    exact hi ⟨c,ρ.symm_apply_eq.mpr ha.symm⟩

end MultiOrder.Lift
end
end
