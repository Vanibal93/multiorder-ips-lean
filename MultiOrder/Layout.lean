module
public import MultiOrder.Syntax

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

abbrev Node (A G : Type) := A ⊕ (G × Fin 3)
abbrev Grid (B S : ℕ) := Fin B × Fin S
abbrev Pick (Z : Type) [Fintype Z] (k : ℕ) := ↥(powersetCard k (univ : Finset Z))

variable {A G Z : Type} {B S k : ℕ}
lemma pick_size [Fintype Z] (p : Pick Z k) : p.val.card = k :=
  (mem_powersetCard.mp p.property).2
lemma count_pick (Z : Type) [Fintype Z] (k : ℕ) :
    Fintype.card (Pick Z k) = (Fintype.card Z).choose k := by
  simp [Pick]

def pairAt [Fintype Z] (p : Pick Z 2) (i : Fin 2) : Z :=
  ((Fintype.equivFinOfCardEq (α := ↥p.val) (by simp [pick_size])).symm i).val
lemma pair_ne [Fintype Z] (p : Pick Z 2) : pairAt p 0 ≠ pairAt p 1 := by
  let e := (Fintype.equivFinOfCardEq (α := ↥p.val) (n := 2) (by simp [pick_size])).symm
  intro h
  exact (by decide : (0:Fin 2) ≠ 1) (e.injective (Subtype.ext h))

lemma pair_cases [Fintype Z] {x y : Z} (ne : x ≠ y) :
    ∃ p : Pick Z 2, (pairAt p 0 = x ∧ pairAt p 1 = y) ∨
      (pairAt p 0 = y ∧ pairAt p 1 = x) := by
  let p : Pick Z 2 := ⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,by simp [ne]⟩⟩
  have h (j : Fin 2) : pairAt p j = x ∨ pairAt p j = y := by
    have hm : pairAt p j ∈ p.val :=
      ((Fintype.equivFinOfCardEq (α := ↥p.val) (n := 2) (by simp [pick_size])).symm j).property
    exact mem_insert.mp hm |>.imp_right mem_singleton.mp
  exact ⟨p,by have := pair_ne p; have := h 0; have := h 1; grind⟩

def owner : Node A G → A ⊕ G
  | .inl a => .inl a
  | .inr (g,_) => .inr g
def rep : A ⊕ G → Node A G
  | .inl a => .inl a
  | .inr g => .inr (g,0)
@[simp] lemma owner_rep (u : A ⊕ G) : owner (rep u) = u := by cases u <;> rfl

structure Legal (p : Node A G → Grid B S) : Prop where
  inj : Function.Injective p
  block : ∀ x y, (p x).1 = (p y).1 ↔ owner x = owner y

def triple (x : Node A G → Prop) (g : G) : Prop := ∃ j, x (.inr (g,j))
def blockOK (z : Grid B S → Prop) : Prop :=
  ∀ i (t : Pick (Fin S) 3), ∃ j ∈ t.val, z (i,j)
def fill (p : Node A G → Grid B S) (x : Node A G → Prop) (i : Grid B S) :=
  ∀ a, p a = i → x a

variable {p : Node A G → Grid B S}
lemma fill_at (hp : Legal p) (x : Node A G → Prop) (a : Node A G) :
    fill p x (p a) ↔ x a := by
  exact ⟨fun h => h a rfl,fun h b e => (hp.inj e).symm ▸ h⟩

lemma blocks_sound (hp : Legal p) {z : Grid B S → Prop} (h : blockOK z) (g : G) :
    triple (fun a => z (p a)) g := by
  let a := fun j => (Sum.inr (g,j) : Node A G)
  let i := (p (a 0)).1
  let f := fun j => (p (a j)).2
  have he (j) : (p (a j)).1 = i := (hp.block _ _).mpr rfl
  have hf : Function.Injective f := by
    intro j j' e
    have h' := hp.inj (show p (a j) = p (a j') from
      Prod.ext ((he j).trans (he j').symm) e)
    exact congrArg Prod.snd (Sum.inr.inj h')
  let t : Pick (Fin S) 3 := ⟨univ.image f,mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]⟩⟩
  obtain ⟨y,hy,hz⟩ := h i t
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact ⟨j,by change z (p (a j)); rwa [show p (a j) = (i,f j) from Prod.ext (he j) rfl]⟩

lemma blocks_complete (hp : Legal p) {x : Node A G → Prop} (h : ∀ g, triple x g) :
    blockOK (fill p x) := by
  intro i t
  by_contra! bad
  have witness (j : ↥t.val) : ∃ a, p a = (i,j.val) ∧ ¬x a := by
    have := bad j.val j.property
    unfold fill at this
    push Not at this
    exact this
  choose f hf hx using witness
  have same (j l : ↥t.val) : owner (f j) = owner (f l) :=
    (hp.block _ _).mp (by rw [hf,hf])
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (congrArg Prod.snd ((hf a).symm.trans (e ▸ hf b)))
  have ht : Fintype.card ↥t.val = 3 := by simp [pick_size]
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ↥t.val by omega)
  cases he : owner (f a) with
  | inl v =>
    have eq (j) : f j = .inl v := by
      have e := (same j a).trans he
      cases hv : f j <;> simp_all only [owner,Sum.inl.injEq,reduceCtorEq]
    obtain ⟨l,r,nr,_⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun _ : ↥t.val => ())
      (by simp [ht])
    exact nr (inj ((eq l).trans (eq r).symm))
  | inr g =>
    have port (j) : ∃ b : Fin 3, f j = .inr (g,b) := by
      have e := (same j a).trans he
      cases hv : f j with
      | inl v => rw [hv] at e; contradiction
      | inr v =>
        rw [hv] at e
        exact ⟨v.2,congrArg Sum.inr (Prod.ext (Sum.inr.inj e) rfl)⟩
    choose d hd using port
    have bij : Function.Bijective d :=
      (Fintype.bijective_iff_injective_and_card d).mpr
        ⟨fun j l e => inj (by rw [hd,hd,e]),by simp [ht]⟩
    obtain ⟨b,hb⟩ := h g
    obtain ⟨j,rfl⟩ := bij.2 b
    exact hx j (by rw [hd]; exact hb)

def OnSides {u T : ℕ} (side : A ⊕ G → Bool) (l r : Selection u T)
    (s : Node A G → Slots u T) : Prop :=
  ∀ a, if side (owner a) then r.Own (s a) else l.Own (s a)

lemma placement [Fintype A] [Fintype G] {u T : ℕ}
    (hU : Fintype.card (A ⊕ G) = u) (side : A ⊕ G → Bool) (l r : Selection u T)
    (hl : l.Size u 3) (hr : r.Size u 3) (dis : Disjoint l.blocks r.blocks) :
    ∃ s : Node A G → Slots u T, Legal s ∧ OnSides side l r s := by
  let label := Fintype.equivFinOfCardEq hU
  let pick (v : Selection u T) (h : v.Size u 3) (j : A ⊕ G) :=
    (Fintype.equivFinOfCardEq (α := ↥v.blocks) ((Fintype.card_coe _).trans h.1)).symm (label j)
  let b := fun j => if side j then (pick r hr j).val else (pick l hl j).val
  have bi : Function.Injective b := by
    intro i j e
    unfold b at e
    split at e <;> split at e
    · exact label.injective (Equiv.injective _ (Subtype.ext e))
    · exact False.elim (disjoint_left.mp dis (pick l hl j).property
        (e ▸ (pick r hr i).property))
    · exact False.elim (disjoint_left.mp dis (pick l hl i).property
        (e.symm ▸ (pick r hr j).property))
    · exact label.injective (Equiv.injective _ (Subtype.ext e))
  let pool (j) := if side j then r else l
  have size (j) : (pool j).Size u 3 := by unfold pool; split <;> assumption
  let chooseSlot (j) := (Fintype.equivFinOfCardEq
    (α := ↥((pool j).slots (b j))) ((Fintype.card_coe _).trans ((size j).2 (b j)))).symm
  let off : Node A G → Fin 3 := fun a => Sum.elim (fun _ => 0) Prod.snd a
  let s : Node A G → Slots u T := fun a => (b (owner a), (chooseSlot (owner a) (off a)).val)
  have hb (x y) : (s x).1 = (s y).1 ↔ owner x = owner y := bi.eq_iff
  refine ⟨s,⟨?_,hb⟩,?_⟩
  · intro x y e
    have hxy := (hb x y).mp (congrArg Prod.fst e)
    have he : (chooseSlot (owner x) (off x)).val = (chooseSlot (owner y) (off y)).val :=
      congrArg Prod.snd e
    rw [hxy] at he
    have ho := (chooseSlot _).injective (Subtype.ext he)
    cases x <;> cases y <;> simp_all only [owner,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      off,Sum.elim_inl,Sum.elim_inr, Prod.ext_iff, and_self]
  · intro a
    have hm : (s a).2 ∈ (pool (owner a)).slots (s a).1 := (chooseSlot _ _).property
    split
    · rename_i h
      exact ⟨by simpa only [s,b,h,↓reduceIte] using (pick r hr (owner a)).property,
        by simpa only [pool,h,↓reduceIte] using hm⟩
    · rename_i h
      exact ⟨by simp [s,b,h],
        by simpa [pool,h] using hm⟩

end MultiOrder.Lift
end
end
