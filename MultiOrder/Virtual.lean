module
public import MultiOrder.Realization

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

/-- D is the input type, G the OR gates and I the indexed cells. -/
structure Net (D G I : Type) where
  arg : G → Bool → Lit (D ⊕ G)
  ends : I → Bool → G
  tag : D ⊕ G → Bool

abbrev Edge (G I : Type) := (G × Fin 3) ⊕ (G × Bool) ⊕ I
def cross (G I : Type) : I ↪ Edge G I :=
  ⟨fun c => .inr (.inr c),fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

namespace Net
variable {D G I X : Type} (v : Net D G I)
structure Good : Prop where
  diff : ∀ g, (v.arg g false).1 ≠ (v.arg g true).1
  fresh : ∀ g s, (v.arg g s).1 ≠ .inr g
  localArg : ∀ g s, v.tag (v.arg g s).1 = v.tag (.inr g)
  localEnd : ∀ c s, v.tag (.inr (v.ends c s)) = s
  privateEnd : Function.Injective (fun c => v.ends c false)

def target (g : G) (j : Fin 3) : Lit (D ⊕ G) :=
  if j = 0 then v.arg g false else if j = 1 then v.arg g true else (.inr g,false)

def side : (D ⊕ G) ⊕ G → Bool := Sum.elim v.tag (fun g => v.tag (.inr g))

def wire : Edge G I → Bin (Node (D ⊕ G) G)
  | .inl (g,j) => ((.inr (g,j),false),(.inl (v.target g j).1,(v.target g j).2))
  | .inr (.inl (g,s)) =>
    ((.inl (v.arg g s).1,!(v.arg g s).2),(.inl (.inr g),true))
  | .inr (.inr c) =>
    ((.inl (.inr (v.ends c false)),true),(.inl (.inr (v.ends c true)),true))

lemma miss (h : v.Good) (g : G) (s : Bool) (c : I)
    (eq : (v.arg g s).1 = .inr (v.ends c false)) (he : g = v.ends c true) : False := by
  have h1 := h.localArg g s
  rw [eq, he, h.localEnd, h.localEnd] at h1
  contradiction

lemma simple (h : v.Good) : SimpleWire v.wire := by
  constructor
  · rintro (⟨g,j⟩|⟨g,s⟩|c)
    · simp [wire]
    · exact fun e => h.fresh g s (Sum.inl.inj e)
    · intro e
      have hv := congrArg v.tag (Sum.inl.inj e)
      rw [h.localEnd,h.localEnd] at hv
      contradiction
  · rintro (⟨g,j⟩|⟨g,s⟩|c) (⟨g',j'⟩|⟨g',s'⟩|c') e <;>
      simp only [wire,Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,false_and] at e ⊢
    · exact e.1
    · obtain ⟨ha,rfl⟩ := e
      refine ⟨rfl,?_⟩
      cases s <;> cases s' <;> first | rfl | exact (h.diff g ha).elim | exact (h.diff g ha.symm).elim
    · exact (v.miss h g s c' e.1 e.2).elim
    · exact (v.miss h g' s' c e.1.symm e.2.symm).elim
    · exact h.privateEnd e.1

def computes (z : D ⊕ G → Prop) : Prop :=
  ∀ g, z (.inr g) ↔ test z (v.arg g false) ∨ test z (v.arg g true)
def extend (z : D ⊕ G → Prop) : Node (D ⊕ G) G → Prop :=
  Sum.elim z (fun (g,j) => test z (v.target g j))

lemma triples (z : D ⊕ G → Prop) (hz : v.computes z) (g : G) :
    triple (v.extend z) g := by
  by_cases ha : test z (v.arg g false)
  · exact ⟨0,ha⟩
  by_cases hb : test z (v.arg g true)
  · exact ⟨1,hb⟩
  exact ⟨2,fun ht => (hz g).mp ht |>.elim ha hb⟩

lemma noncross (z : D ⊕ G → Prop) (hz : v.computes z)
    (e : Edge G I) (ne : e ∉ Set.range (cross G I)) : hit2 (v.extend z) (v.wire e) := by
  rcases e with ⟨g,j⟩|⟨g,s⟩|c
  · change ¬test z (v.target g j) ∨ test z (v.target g j)
    exact Classical.or_iff_not_imp_left.mpr not_not.mp
  · change test z (neg (v.arg g s)) ∨ z (.inr g)
    rw [test_neg,hz]
    cases s <;> tauto
  · exact (ne ⟨c,rfl⟩).elim

lemma sound (y : Node (D ⊕ G) G → Prop) (t : ∀ g, triple y g)
    (b : ∀ e, hit2 y (v.wire e)) :
    let z := fun a => y (.inl a)
    v.computes z ∧ ∀ c, z (.inr (v.ends c false)) ∨ z (.inr (v.ends c true)) := by
  intro z
  refine ⟨?_,fun c => b (.inr (.inr c))⟩
  intro g
  have hk (s : Bool) : test z (v.arg g s) → z (.inr g) := by
    have h := b (.inr (.inl (g,s)))
    change test z (neg (v.arg g s)) ∨ z (.inr g) at h
    rw [test_neg] at h
    exact fun ht => h.resolve_left (not_not.mpr ht)
  refine ⟨?_,fun h => h.elim (hk false) (hk true)⟩
  intro hg
  obtain ⟨j,hj⟩ := t g
  have hb := b (.inl (g,j))
  change ¬y (.inr (g,j)) ∨ test z (v.target g j) at hb
  have ht := hb.resolve_left (not_not.mpr hj)
  unfold target at ht
  split at ht
  · exact .inl ht
  · split at ht
    · exact .inr ht
    · exact (ht hg).elim

lemma extend_local (h : v.Good) (Z : X → X → D ⊕ G → Prop)
    (hZ : ∀ a x y x' y', (if v.tag a then y = y' else x = x') →
      (Z x y a ↔ Z x' y' a)) :
    Local v.side (fun x y => v.extend (Z x y)) := by
  rintro (a|⟨g,j⟩) x y x' y' e
  · exact hZ _ _ _ _ _ e
  · change test (Z x y) (v.target g j) ↔ test (Z x' y') (v.target g j)
    have ht : v.tag (v.target g j).1 = v.tag (.inr g) := by
      unfold target
      split
      · exact h.localArg _ _
      · split
        · exact h.localArg _ _
        · rfl
    have he := hZ (v.target g j).1 x y x' y' (by rw [ht]; exact e)
    simp only [test,he]
end Net

end MultiOrder.Lift
end
end
