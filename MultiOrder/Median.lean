module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Lemma 4. All positions refer to ranks in the full physical permutation.
We represent lists by their underlying finite sets, without repetition. -/

@[expose] public section
open Finset
namespace MultiOrder
section Halves
variable {α : Type} [DecidableEq α] {k : ℕ}

/-- A lower median is an attained value. The low side includes it. -/
theorem lower_median (S : Finset α) (f : α → ℕ) (hf : Function.Injective f)
    (hS : S.card = 2*k) (hk : 0 < k) :
    ∃ L H : Finset α, ∃ m : ℕ,
      L ⊆ S ∧ H ⊆ S ∧ L.card = k ∧ H.card = k ∧ Disjoint L H ∧
      (∃ a ∈ L, f a = m) ∧ (∀ a ∈ L, f a ≤ m) ∧ (∀ a ∈ H, m < f a) := by
  obtain ⟨L,hL,hmin⟩ := exists_min_image (S.powersetCard k)
    (fun A => ∑ a ∈ A, f a) (powersetCard_nonempty.mpr (by omega))
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hL
  obtain ⟨a,ha,ham⟩ := L.exists_max_image f (card_pos.mp (by omega))
  refine ⟨L,S \ L,f a,hs,sdiff_subset, hc, ?_, ?_, ⟨a,ha,rfl⟩,ham,?_⟩
  · rw [card_sdiff_of_subset hs]
    omega
  · exact disjoint_left.mpr fun x hx hz => (mem_sdiff.mp hz).2 hx
  · intro y hy
    obtain ⟨hyS,hyL⟩ := mem_sdiff.mp hy
    have hy' : y ∉ L.erase a := fun h => hyL (mem_of_mem_erase h)
    have hv : insert y (L.erase a) ∈ S.powersetCard k := by
      rw [mem_powersetCard]
      refine ⟨insert_subset hyS ((erase_subset _ _).trans hs),?_⟩
      rw [card_insert_of_notMem hy']
      exact (card_erase_add_one ha).trans hc
    have tv := hmin _ hv
    rw [sum_insert hy'] at tv
    have hu := sum_erase_add L f ha
    have ne : f a ≠ f y := fun he => hyL (hf he ▸ ha)
    omega
end Halves

abbrev Pos (b r : ℕ) := (Fin b × Fin r) ↪ ℕ
structure Pool (b r : ℕ) where
  blocks : Finset (Fin b)
  slots : Fin b → Finset (Fin r)

namespace Pool
variable {b r a d : ℕ} {p q p' q' : Pool b r}

def Size (p : Pool b r) (a d : ℕ) : Prop :=
  p.blocks.card = a ∧ ∀ i, (p.slots i).card = d
def Sub (p q : Pool b r) : Prop :=
  p.blocks ⊆ q.blocks ∧ ∀ i, p.slots i ⊆ q.slots i
def Own (p : Pool b r) (z : Fin b × Fin r) : Prop :=
  z.1 ∈ p.blocks ∧ z.2 ∈ p.slots z.1
def Early (f : Pos b r) (m : ℕ) (p : Pool b r) : Prop := ∀ z, p.Own z → f z ≤ m
def Late (f : Pos b r) (m : ℕ) (p : Pool b r) : Prop := ∀ z, p.Own z → m < f z
def Separated (f : Pos b r) (p q : Pool b r) : Prop :=
  ∃ m, (Early f m p ∧ Late f m q) ∨ (Early f m q ∧ Late f m p)

lemma sub_refl (p : Pool b r) : p.Sub p := ⟨fun _ h => h,fun _ _ h => h⟩
lemma Sub.trans (h : p.Sub p') (h' : p'.Sub q) : p.Sub q :=
  ⟨h.1.trans h'.1,fun i => (h.2 i).trans (h'.2 i)⟩
lemma Sub.own (h : p.Sub q) {z} (hz : p.Own z) : q.Own z :=
  ⟨h.1 hz.1,h.2 _ hz.2⟩
lemma Separated.sub {f : Pos b r} (h : Separated f p q) (hp : p'.Sub p)
    (hq : q'.Sub q) : Separated f p' q' := by
  obtain ⟨m,h⟩ := h
  refine ⟨m,?_⟩
  rcases h with h|h
  · exact .inl ⟨fun z hz => h.1 z (hp.own hz),fun z hz => h.2 z (hq.own hz)⟩
  · exact .inr ⟨fun z hz => h.1 z (hq.own hz),fun z hz => h.2 z (hp.own hz)⟩

theorem split_pool (f : Pos b r) (hp : p.Size (2*a) (2*d)) (ha : 0 < a) (hd : 0 < d) :
    ∃ L H : Pool b r, ∃ m, L.Sub p ∧ H.Sub p ∧ L.Size a d ∧ H.Size a d ∧
      Disjoint L.blocks H.blocks ∧ Early f m L ∧ Late f m H := by
  have slotHalf (i : Fin b) := lower_median (p.slots i) (fun j => f (i,j))
    (fun _ _ h => congrArg Prod.snd (f.injective h)) (hp.2 i) hd
  choose l h key hl hh cl ch _dis hm lo hi using slotHalf
  have inj : Function.Injective key := by
    intro i j e
    obtain ⟨x,_,hx⟩ := hm i
    obtain ⟨y,_,hy⟩ := hm j
    exact congrArg Prod.fst (f.injective (hx.trans (e.trans hy.symm)))
  obtain ⟨L,H,m,hL,hH,cL,cH,dis,_,elow,ehigh⟩ := lower_median p.blocks key inj hp.1 ha
  refine ⟨⟨L,l⟩,⟨H,h⟩,m,⟨hL,hl⟩,⟨hH,hh⟩,⟨cL,cl⟩,⟨cH,ch⟩,dis,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨hi',hj⟩
    exact (lo i j hj).trans (elow i hi')
  · rintro ⟨i,j⟩ ⟨hi',hj⟩
    exact (ehigh i hi').trans (hi i j hj)

lemma advance (f : Pos b r) (h1 : p.Size (2*a) (2*d)) (h2 : q.Size (2*a) (2*d))
    (ha : 0 < a) (hd : 0 < d) :
    ∃ x y : Pool b r, x.Sub p ∧ y.Sub q ∧ x.Size a d ∧ y.Size a d ∧ Separated f x y := by
  obtain ⟨L,H,m,sl,sh,cl,ch,_,el,eh⟩ := split_pool f h1 ha hd
  obtain ⟨U,V,k,su,sv,cu,cv,_,eu,ev⟩ := split_pool f h2 ha hd
  rcases le_total m k with h|h
  · exact ⟨L,V,sl,sv,cl,cv,m,.inl ⟨el,fun z hz => h.trans_lt (ev z hz)⟩⟩
  · exact ⟨H,U,sh,su,ch,cu,k,.inr ⟨eu,fun z hz => h.trans_lt (eh z hz)⟩⟩

lemma halve_size {u t : ℕ} (h : p.Size (u*2^(t+1)) (3*2^(t+1))) :
    p.Size (2*(u*2^t)) (2*(3*2^t)) := by
  simpa only [pow_succ,← mul_assoc,mul_comm _ (2 : ℕ)] using h

theorem refine_pools (orders : List (Pos b r)) {u : ℕ} (hu : 0 < u)
    (h1 : p.Size (u*2^orders.length) (3*2^orders.length))
    (h2 : q.Size (u*2^orders.length) (3*2^orders.length)) :
    ∃ x y : Pool b r, x.Sub p ∧ y.Sub q ∧ x.Size u 3 ∧ y.Size u 3 ∧
      ∀ f ∈ orders, Separated f x y := by
  induction orders generalizing p q with
  | nil =>
    simp at h1 h2
    exact ⟨p,q,sub_refl _,sub_refl _,h1,h2,by simp⟩
  | cons f rest ih =>
    rw [List.length_cons] at h1 h2
    obtain ⟨l,h,sl,sh,cl,ch,es⟩ := advance f (halve_size h1) (halve_size h2)
      (Nat.mul_pos hu (Nat.pow_pos (by decide))) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    obtain ⟨x,y,sx,sy,cx,cy,sep⟩ := ih cl ch
    refine ⟨x,y,sx.trans sl,sy.trans sh,cx,cy,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact es.sub sx sy
    · exact sep g hg

theorem initial_split (orders : List (Pos b r)) {u : ℕ} (hu : 0 < u)
    (nonempty : 0 < orders.length)
    (hp : p.Size (u*2^orders.length) (3*2^orders.length)) :
    ∃ x y : Pool b r, x.Size u 3 ∧ y.Size u 3 ∧ Disjoint x.blocks y.blocks ∧
      ∀ f ∈ orders, Separated f x y := by
  cases orders with
  | nil => simp at nonempty
  | cons f rest =>
    rw [List.length_cons] at hp
    obtain ⟨l,h,m,_,_,cl,ch,dis,el,eh⟩ := split_pool f (halve_size hp)
      (Nat.mul_pos hu (Nat.pow_pos (by decide))) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    obtain ⟨x,y,sx,sy,cx,cy,sep⟩ := refine_pools rest hu cl ch
    refine ⟨x,y,cx,cy,dis.mono sx.1 sy.1,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact Separated.sub ⟨m,.inl ⟨el,eh⟩⟩ sx sy
    · exact sep g hg
end Pool

def position {b r M : ℕ} (slot : (Fin b × Fin r) ↪ Fin M)
    (π : Equiv.Perm (Fin M)) : Pos b r :=
  ⟨fun z => (π (slot z)).val,fun _ _ h =>
    slot.injective (π.injective (Fin.ext h))⟩

/-- Lemma 4. A permutation maps a physical variable to its zero-based position.
T may be one and the given family may be empty. All cuts are in the full orders. -/
theorem block_medians {u T M : ℕ} (hu : 0 < u) (hT : 0 < T)
    (slot : (Fin (u*2^T) × Fin (3*2^T)) ↪ Fin M)
    (orders : Finset (Equiv.Perm (Fin M))) (ht : orders.card ≤ T) :
    ∃ x y : Pool (u*2^T) (3*2^T), x.Size u 3 ∧ y.Size u 3 ∧
      Disjoint x.blocks y.blocks ∧ ∀ π ∈ orders, Pool.Separated (position slot π) x y := by
  let p : Pool (u*2^T) (3*2^T) := ⟨univ,fun _ => univ⟩
  let fs := orders.toList.map (position slot) ++
    List.replicate (T-orders.card) (position slot (Equiv.refl _))
  have he : fs.length = T := by simp [fs, Nat.add_sub_of_le ht]
  have hp : p.Size (u*2^fs.length) (3*2^fs.length) := by simp [Pool.Size,p,he]
  obtain ⟨x,y,hx,hy,dis,sep⟩ := Pool.initial_split fs hu (by omega) hp
  refine ⟨x,y,hx,hy,dis,?_⟩
  intro π hπ
  exact sep _ (List.mem_append_left _ (List.mem_map.mpr ⟨π,mem_toList.mpr hπ,rfl⟩))

end MultiOrder
end
