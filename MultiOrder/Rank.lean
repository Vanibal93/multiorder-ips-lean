module
public import MultiOrder.Dual

/-! Column rank over the binary field. The matrices here are functions of
two indices. A pointwise product of two such functions is Hadamard product. -/

@[expose] public section
noncomputable section
open Finset Module Submodule SemanticD4Core SemanticD4Core.D4
namespace MultiOrder
section Ranks
variable {X Y I : Type} [Fintype X]

def cols (H : X → Y → K) : Submodule K (X → K) :=
  span K (Set.range fun y => fun x => H x y)
def rk (H : X → Y → K) := finrank K (cols H)

omit [Fintype X] in
lemma column_mem (H : X → Y → K) (y : Y) :
    (fun x => H x y) ∈ cols H := subset_span ⟨y,rfl⟩

lemma rk_le [Fintype I] (H : X → Y → K) (v : I → X → K)
    (h : ∀ y, (fun x => H x y) ∈ span K (Set.range v)) :
    rk H ≤ Fintype.card I := by
  classical
  have sub : cols H ≤ span K (Set.range v) := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact h y
  refine (finrank_mono sub).trans ((finrank_span_le_card _).trans ?_)
  simpa using (card_image_le (s := univ) (f := v))

omit [Fintype X] in
lemma rk_zero : rk (0 : X → Y → K) = 0 := by
  have h : cols (0 : X → Y → K) = ⊥ := by
    apply bot_unique
    apply span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact zero_mem _
  rw [rk, h, finrank_bot]

lemma rk_add (A B : X → Y → K) : rk (A + B) ≤ rk A + rk B := by
  have sub : cols (A+B) ≤ cols A ⊔ cols B := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,column_mem A y,_,column_mem B y,rfl⟩
  exact (finrank_mono sub).trans ((Nat.le_add_right _ _).trans
    (finrank_sup_add_finrank_inf_eq (cols A) (cols B)).le)

lemma rk_sum (s : Finset I) (f : I → X → Y → K) :
    rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rk_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (rk_add _ _).trans (Nat.add_le_add_left ih _)

lemma rk_scale (H : X → Y → K) (a : X → K) (b : Y → K) :
    rk (fun x y => a x * b y * H x y) ≤ rk H := by
  let L := LinearMap.mulLeft K a
  have sub : cols (fun x y => a x * b y * H x y) ≤ (cols H).map L := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    refine ⟨_,Submodule.smul_mem _ (b y) (column_mem H y), ?_⟩
    funext x
    change a x * (b y * H x y) = a x * b y * H x y
    rw [mul_assoc]
  exact (finrank_mono sub).trans (finrank_map_le _ _)

lemma rk_factored [Fintype I] (H : X → Y → K) (a : I → X → K) (b : I → Y → K)
    (e : ∀ x y, H x y = ∑ i, a i x * b i y) :
    rk H ≤ Fintype.card I := by
  refine rk_le H a fun y => ?_
  have he : (fun x => H x y) = ∑ i, b i y • a i := by
    funext x
    rw [e,Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)

lemma rk_factored_mul [Fintype I] (H A : X → Y → K) (a : I → X → K) (b : I → Y → K)
    (e : ∀ x y, A x y = ∑ i, a i x * b i y) :
    rk (A * H) ≤ Fintype.card I * rk H := by
  have he : A * H = ∑ i, fun x y => a i x * b i y * H x y := by
    funext x y
    rw [Pi.mul_apply,Pi.mul_apply,e,sum_mul,Finset.sum_apply,Finset.sum_apply]
  rw [he]
  refine (rk_sum _ _).trans ?_
  simpa using (Finset.sum_le_card_nsmul univ
    (fun i => rk (fun x y => a i x * b i y * H x y)) (rk H)
    (fun i _ => rk_scale H (a i) (b i)))
end Ranks

abbrev Word (n : ℕ) (A : Type) := Fin n → A
variable {n : ℕ} {A : Type} [DecidableEq A]

def eqBits (x y : Word n A) : Cube n := fun j => decide (x j = y j)

def eqMatrix (A : Type) [DecidableEq A] (h : BoolFn n) :
    Word n A → Word n A → K := fun x y => h (eqBits x y)

abbrev Other (o : A) := {a : A // a ≠ o}

def embed {o : A} (x : Word n (Other o)) : Word n A := fun j => (x j).val

def mix {o : A} (v : Word n (Other o)) (z : Cube n) : Word n A :=
  fun j => if z j then (v j).val else o

/-- This is the action on products of the differences of unit vectors
e_v - e_o. Restrict the output to words omitting o in every coordinate. -/
lemma diff_identity (h : BoolFn n) (hs : (∑ z, h z) = 1) {o : A}
    (x v : Word n (Other o)) :
    ∑ z, eqMatrix A h (embed x) (mix v z) = if v = x then 1 else 0 := by
  by_cases e : v = x
  · subst v
    have he : ∀ z, eqBits (embed x) (mix x z) = z := by
      intro z
      funext j
      cases hz : z j <;> simp [eqBits,embed,mix,hz,(x j).property]
    simp [eqMatrix,he,hs]
  · rw [ite_eq_right e]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    have ne : (x j).val ≠ (v j).val := fun h' => hj (Subtype.ext h'.symm)
    apply parity_vanish _ j
    intro z
    apply congrArg h
    funext i
    by_cases ei : i = j
    · subst i
      cases hz : z j <;> simp [eqBits,embed,mix,flip,hz,ne,(x j).property]
    · simp [eqBits,mix,flip,ei]

variable [Fintype A]

theorem eq_rank_lower (o : A) (h : BoolFn n) (hs : (∑ z, h z) = 1) :
    (Fintype.card A - 1)^n ≤ rk (eqMatrix A h) := by
  let I := Word n (Other o)
  let H := eqMatrix A h
  let L := LinearMap.funLeft K K (embed : I → Word n A)
  let p : I → I → K := fun v x => if v = x then 1 else 0
  have hp (v : I) : p v ∈ (cols H).map L := by
    refine ⟨∑ z, (fun x => H x (mix v z)),sum_mem (fun z _ => column_mem H _),?_⟩
    funext x
    rw [LinearMap.funLeft_apply,Finset.sum_apply]
    exact diff_identity h hs x v
  have ht : (cols H).map L = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    have hf : f = ∑ v, f v • p v := by
      funext x
      simp [p]
    rw [hf]
    exact sum_mem fun v _ => Submodule.smul_mem _ _ (hp v)
  have bound := finrank_map_le L (cols H)
  rw [ht,finrank_top,finrank_pi] at bound
  have hc : Fintype.card (Other o) = Fintype.card A - 1 := by
    simp [Other]
  change Fintype.card (Fin n → Other o) ≤ _ at bound
  rw [Fintype.card_fun,Fintype.card_fin,hc] at bound
  exact bound

lemma rank_eq_monomial (P : Vars n) :
    rk (eqMatrix A (mon P)) ≤ (Fintype.card A)^P.card := by
  let cut : Word n A → (↥P → A) := fun x j => x j.val
  let v : (↥P → A) → Word n A → K := fun t x => if cut x = t then 1 else 0
  have h : rk (eqMatrix A (mon P)) ≤ Fintype.card (↥P → A) := by
    apply rk_le _ v
    intro y
    refine subset_span ⟨cut y, ?_⟩
    funext x
    have he : cut x = cut y ↔ ∀ j ∈ P, x j = y j := by
      constructor
      · exact fun e j hj => congrFun e ⟨j,hj⟩
      · exact fun e => funext fun j => e j j.property
    simp [v,eqMatrix,mon,eqBits,he]
  simpa [Fintype.card_fun] using h

def cell (S : Vars n) (u v : Word n A) : Word n A → Word n A → K :=
  fun x y => (if ∀ j ∈ S, x j = u j then 1 else 0) *
    (if ∀ j ∈ S, y j = v j then 1 else 0)

omit [Fintype A] in
lemma cell_pin (h : BoolFn n) (S : Vars n) (b : Cube n) (u v : Word n A)
    (hb : ∀ j ∈ S, eqBits u v j = b j) :
    eqMatrix A h * cell S u v = eqMatrix A (pull S b h) * cell S u v := by
  funext x y
  by_cases hx : ∀ j ∈ S, x j = u j
  · by_cases hy : ∀ j ∈ S, y j = v j
    · have e : pin S b (eqBits x y) = eqBits x y := by
        funext j
        by_cases hj : j ∈ S
        · rw [pin,ite_eq_left hj, ← hb j hj]
          simp [eqBits,hx j hj,hy j hj]
        · simp [pin,hj]
      change h (eqBits x y) * _ = h (pin S b (eqBits x y)) * _
      rw [e]
    · simp [cell,hy]
  · simp [cell,hx]

lemma mask_monomial (a : K) (S P : Vars n) (u v : Word n A) :
    rk (eqMatrix A (a • mon P) * cell S u v) ≤ (Fintype.card A)^P.card := by
  let f : Word n A → K := fun x => a * (if ∀ j ∈ S, x j = u j then 1 else 0)
  let g : Word n A → K := fun y => if ∀ j ∈ S, y j = v j then 1 else 0
  have e : eqMatrix A (a • mon P) * cell S u v =
      fun x y => f x * g y * eqMatrix A (mon P) x y := by
    funext x y
    simp only [eqMatrix,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,f,g,cell]
    ac_rfl
  rw [e]
  exact (rk_scale _ f g).trans (rank_eq_monomial _)

lemma mask_rank_upper (o : A) (h : BoolFn n) (S : Vars n) (b : Cube n) (u v : Word n A)
    (hb : ∀ j ∈ S, eqBits u v j = b j) {d : ℕ} (hr : smallRep Sᶜ d (pull S b h)) :
    rk (eqMatrix A h * cell S u v) ≤ 2^(n-S.card) * (Fintype.card A)^d := by
  obtain ⟨a,ha,he⟩ := hr
  rw [cell_pin _ _ _ _ _ hb,he]
  let f := fun P => eqMatrix A (a P • mon P) * cell S u v
  have e : eqMatrix A (∑ P ∈ Sᶜ.powerset, a P • mon P) * cell S u v =
      ∑ P ∈ Sᶜ.powerset, f P := by
    funext x y
    simp only [Pi.mul_apply,eqMatrix,Finset.sum_apply,sum_mul,f]
  rw [e]
  have hm (P : Vars n) (hp : P ∈ Sᶜ.powerset) : rk (f P) ≤ (Fintype.card A)^d := by
    by_cases hP : P.card ≤ d
    · have hn : Nonempty A := ⟨o⟩
      exact (mask_monomial _ _ _ _ _).trans (Nat.pow_le_pow_right Fintype.card_pos hP)
    · have hz : f P = 0 := by
        funext x y
        simp [f, eqMatrix,ha P hp (by omega)]
      rw [hz,rk_zero]
      exact Nat.zero_le _
  refine (rk_sum _ _).trans ?_
  simpa [card_powerset,card_compl] using
    sum_le_card_nsmul Sᶜ.powerset (fun P => rk (f P)) _ hm

/-- Lemma 3, for any nonempty finite equality alphabet and any compatible cell.
k denotes the base degree D and the clause support S has size ℓ. -/
theorem eq_mask_ranks (o : A) {k ℓ : ℕ} (h : BoolFn n) (hs : (∑ z, h z) = 1)
    (S : Vars n) (hS : S.card = ℓ) (b : Cube n)
    (hr : smallRep Sᶜ (n-k-1) (pull S b h)) :
    (Fintype.card A - 1)^n ≤ rk (eqMatrix A h) ∧
      ∀ u v : Word n A, (∀ j ∈ S, eqBits u v j = b j) →
        rk (eqMatrix A h * cell S u v) ≤ 2^(n-ℓ) * (Fintype.card A)^(n-k-1) := by
  refine ⟨eq_rank_lower o h hs, fun u v hb => ?_⟩
  rw [← hS]
  exact mask_rank_upper o h S b u v hb hr

end MultiOrder
end
end
