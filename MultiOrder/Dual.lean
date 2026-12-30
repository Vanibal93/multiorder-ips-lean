module
public import SemanticD4.Expansion
public import Mathlib.Data.Fintype.Pi

/-! Lemma 2. The Boolean ring is represented by functions, in the squarefree
basis of M4. The top coefficient is detected by parity. A subcube polynomial
is represented on the full cube by ignoring its pinned coordinates. -/

@[expose] public section
noncomputable section
open Finset Module Submodule SemanticD4Core SemanticD4Core.D4
namespace MultiOrder

abbrev K := ZMod 2
variable {n m s k : ℕ} {c : ℝ} {F : CNF n m}

def functional (F : CNF n m) (s k : ℕ) : BoolFn n →ₗ[K] K :=
  (squareBasis n).constr K (fun A =>
    if A.card ≤ k then red F s (mon A) (fun _ => false) else 0)

lemma functional_mon (F : CNF n m) (s k : ℕ) (A : Vars n) :
    functional F s k (mon A) =
      if A.card ≤ k then red F s (mon A) (fun _ => false) else 0 := by
  have h : squareBasis n A = mon A := congrFun (basis_coe n) A
  conv => lhs; rw [← h]
  exact Basis.constr_basis _ _ _ _

lemma functional_low (F : CNF n m) (s : ℕ) {p : BoolFn n} (hp : p ∈ degLe n k) :
    functional F s k p = red F s p (fun _ => false) := by
  unfold degLe at hp
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨A,ha,rfl⟩ := h
    change A.card ≤ k at ha
    rw [functional_mon, ite_eq_left ha]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,Pi.add_apply,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,Pi.smul_apply,hx]

lemma functional_one (he : Expands F s c) (k : ℕ) : functional F s k 1 = 1 := by
  rw [← mon_empty, functional_mon, ite_eq_left (by simp),
    empty_support_fixed (supp_empty he), mon_empty, Pi.one_apply]

def point (x : Cube n) : BoolFn n := fun y => if x = y then 1 else 0
def dual (L : BoolFn n →ₗ[K] K) : BoolFn n := fun x => L (point x)

theorem dual_pairing (L : BoolFn n →ₗ[K] K) (p : BoolFn n) :
    L p = ∑ x, dual L x * p x := by
  have h : p = ∑ z, p z • point z := by
    funext y
    simp [Pi.smul_apply, point]
  calc
    L p = L (∑ z, p z • point z) := congrArg L h
    _ = _ := by simp [dual, map_sum, mul_comm]

def flip (i : Fin n) (x : Cube n) : Cube n :=
  fun j => if j = i then !(x j) else x j

lemma parity_vanish (g : BoolFn n) (i : Fin n) (hi : ∀ x, g (flip i x) = g x) :
    ∑ x, g x = 0 := by
  refine sum_involution (fun x _ => flip i x) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro x _
    rw [hi]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · intro x _ _ e
    have h := congrFun e i
    cases hx : x i <;> simp [flip,hx] at h
  · intro x _
    funext j
    by_cases e : j = i <;> simp [flip,e]

lemma lower_parity (hn : 0 < n) {p : BoolFn n} (hp : p ∈ degLe n (n-1)) :
    ∑ x, p x = 0 := by
  unfold degLe at hp
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨A,hA,rfl⟩ := hf
    change A.card ≤ n-1 at hA
    have hc : 0 < Aᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨i,hi⟩ := card_pos.mp hc
    apply parity_vanish _ i
    intro x
    have he : ∀ j ∈ A, flip i x j = x j := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact mem_compl.mp hi hj
      simp [flip,hji]
    unfold mon
    exact if_congr (forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]) rfl rfl
  | zero => simp
  | add x y _ _ hx hy => simp [sum_add_distrib,hx,hy]
  | smul a x _ hx => simp [← Finset.mul_sum,hx]

def nots (U : Vars n) : BoolFn n := ∏ i ∈ U, (1 + X i)

lemma nots_degree (U : Vars n) : nots U ∈ degLe n U.card := by
  induction U using Finset.induction_on with
  | empty => simpa [nots] using one_deg n 0
  | @insert i U hi ih =>
    rw [nots,prod_insert hi,card_insert_of_notMem hi, Nat.add_comm]
    exact mul_deg (add_mem (one_deg n 1) (Xdeg i)) ih

lemma functional_kill (he : Expands F s c) (hk : k+1 ≤ D c s)
    (hw : WidthLe F k) (i : Fin m) (U : Vars n)
    (h : (F i).vars.card + U.card ≤ k) :
    functional F s k (falsity (F i) * nots U) = 0 := by
  have d := on_degree _ (falsity_on (F i))
  have a : Derives (axiomsOf F) k (falsity (F i)) :=
    .input ⟨i,rfl⟩ (deg_mono (hw i) d)
  have b := pc_multiply a d (nots_degree U) h
  have z := degree_soundness (ordinary_cnf_pseudo_reduction he hk hw) b
  have d' := deg_mono (Nat.add_comm _ _ ▸ h : U.card + (F i).vars.card ≤ k)
    (mul_deg (nots_degree U) d)
  rw [mul_comm,functional_low F s d', (red_zeros d').mp z,Pi.zero_apply]

def bad (A : Clause n) : Cube n := fun j => !(A.sign j)

lemma falsity_eq (A : Clause n) (ha : A.taut = false) (y : Cube n) :
    falsity A y = if ∀ j ∈ A.vars, y j = bad A j then 1 else 0 := by
  have iff0 := falsity_zero_iff A y
  rw [ha] at iff0
  split
  · rename_i eq
    rcases bit (falsity A y) with h|h
    · rcases iff0.mp h with h|⟨i,hi,e⟩
      · contradiction
      have z := eq i hi
      cases hsign : A.sign i <;> simp [bad,hsign,e] at z
    exact h
  · rename_i ne
    apply iff0.mpr
    right
    by_contra h
    apply ne
    intro i hi
    have hh : y i ≠ A.sign i := fun e => h ⟨i,hi,e⟩
    cases h1 : A.sign i <;> cases h2 : y i <;> simp_all [bad]

/-- A squarefree expansion on U with a degree bound. -/
def smallRep (U : Vars n) (d : ℕ) (f : BoolFn n) : Prop :=
  ∃ a : Vars n → K, (∀ P ∈ U.powerset, d < P.card → a P = 0) ∧
    f = ∑ P ∈ U.powerset, a P • mon P

lemma smallRep.degree {U : Vars n} {d : ℕ} {f : BoolFn n} (h : smallRep U d f) :
    f ∈ degLe n d := by
  obtain ⟨a,ha,rfl⟩ := h
  refine sum_mem fun P hp => ?_
  by_cases hd : P.card ≤ d
  · exact Submodule.smul_mem _ _ (mon_mem hd)
  · rw [ha P hp (by omega), zero_smul]
    exact zero_mem _

lemma mon_prod (P : Vars n) (x : Cube n) : mon P x = ∏ i ∈ P, X i x := by
  induction P using Finset.induction_on with
  | empty => simp [mon_empty]
  | @insert i P hi ih => rw [← Xmon,Pi.mul_apply,prod_insert hi,ih]

lemma match_bit (i : Fin n) (x y : Cube n) :
    X i x + (1 + X i y) = if y i = x i then 1 else 0 := by
  cases a : x i <;> cases b : y i <;> simp [X,mon,a,b] <;> decide

lemma point_expansion (A : Clause n) (ha : A.taut = false) (x : Cube n) :
    point (pin A.vars (bad A) x) =
      ∑ P ∈ A.varsᶜ.powerset, mon P x • (falsity A * nots (A.varsᶜ \ P)) := by
  funext y
  have he : point (pin A.vars (bad A) x) y =
      falsity A y * ∏ j ∈ A.varsᶜ, (X j x + (1 + X j y)) := by
    rw [falsity_eq A ha y]
    by_cases e : pin A.vars (bad A) x = y
    · subst y
      have ht : ∀ j ∈ A.vars, pin A.vars (bad A) x j = bad A j := by
        intro j hj
        simp [pin,hj]
      rw [ite_eq_left ht,one_mul,prod_eq_one]
      · simp [point]
      · intro j hj
        rw [match_bit]
        simp [pin,mem_compl.mp hj]
    · rw [point,ite_eq_right e]
      split
      · rename_i h
        have h' : ∃ j ∈ A.varsᶜ, y j ≠ x j := by
          by_contra! hh
          apply e
          funext j
          by_cases hj : j ∈ A.vars
          · simp [pin,hj,h j hj]
          · simp [pin,hj,hh j (mem_compl.mpr hj)]
        obtain ⟨j,hj,ne⟩ := h'
        rw [prod_eq_zero hj (by rw [match_bit, ite_eq_right ne]),mul_zero]
      · rw [zero_mul]
  rw [he,prod_add,mul_sum,Finset.sum_apply]
  refine sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,nots, Finset.prod_apply,mon_prod]
  rw [mul_left_comm]
  rfl

lemma small_restriction (he : Expands F s c) (hk : k+1 ≤ D c s) (hw : WidthLe F k)
    (i : Fin m) (ha : (F i).taut = false) :
    smallRep (F i).varsᶜ (n-k-1)
      (pull (F i).vars (bad (F i)) (dual (functional F s k))) := by
  refine ⟨fun P => functional F s k (falsity (F i) * nots ((F i).varsᶜ \ P)), ?_, ?_⟩
  · intro P hp hd
    apply functional_kill he hk hw
    have h := mem_powerset.mp hp
    have u := card_le_card h
    rw [card_sdiff_of_subset h,card_compl,Fintype.card_fin]
    rw [card_compl,Fintype.card_fin] at u
    omega
  · funext x
    change functional F s k (point (pin (F i).vars (bad (F i)) x)) = _
    rw [point_expansion _ ha, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun P _ => ?_
    rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

/-- Lemma 2. k is the manuscript's D. Degree exactly n is membership at n
and nonmembership at n-1. Pinned coordinates do not occur in the small expansion. -/
theorem dual_poly_degree_drop (he : Expands F s c) (hk : k+1 ≤ D c s)
    (hn : 0 < n) (hw : WidthLe F k) (ordinary : ∀ i, (F i).taut = false) :
    let h := dual (functional F s k)
    (∑ x, h x) = 1 ∧ h ∈ degLe n n ∧ h ∉ degLe n (n-1) ∧
    ∀ i, pull (F i).vars (bad (F i)) h ∈ degLe n (n-k-1) ∧
      smallRep (F i).varsᶜ (n-k-1) (pull (F i).vars (bad (F i)) h) := by
  have hsum : (∑ x, dual (functional F s k) x) = 1 := by
    simpa using (dual_pairing (functional F s k) 1).symm.trans (functional_one he k)
  refine ⟨hsum, ?_, fun h => one_ne_zero (hsum.symm.trans (lower_parity hn h)), ?_⟩
  · have h : span (ZMod 2) (Set.range (@mon n)) ≤ degLe n n := by
      refine span_le.mpr ?_
      rintro _ ⟨P,rfl⟩
      exact mon_mem (by simpa using card_le_univ P)
    exact h (all_mon _)
  · intro i
    have h := small_restriction he hk hw i (ordinary i)
    exact ⟨h.degree,h⟩

end MultiOrder
end
end
