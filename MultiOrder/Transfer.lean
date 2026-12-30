module
public import MultiOrder.Rank
public import MultiOrder.Median
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul

/-! The algebraic part of Lemma 5 and the finite width transfer. The polynomial
identity lives in an actual multivariate polynomial ring. A position permutation
maps variable indices to positions (inverse of the reading list). -/
@[expose] public section
noncomputable section
open Finset
namespace MultiOrder

abbrev Poly (M : ℕ) := MvPolynomial (Fin M) K
abbrev Mat (w : ℕ) (R : Type) := Matrix (Fin w) (Fin w) R
abbrev Order (M : ℕ) := Equiv.Perm (Fin M)

variable {M w : ℕ} {X Y : Type}

/-- Width-w padded matrix program, with constant endpoints given by a row
and a column of two constant matrices. Identity layers permit omissions. -/
structure Program (M w : ℕ) where
  pos : Order M
  layer : Fin M → Mat w (Polynomial K)
  left : Mat w K
  right : Mat w K
  src : Fin w
  dst : Fin w

def Forward (π : Order M) (Φ : X → Y → Fin M → K) (cut : ℕ) : Prop :=
  (∀ i, (π i).val ≤ cut → ∀ x y y', Φ x y i = Φ x y' i) ∧
  (∀ i, cut < (π i).val → ∀ y x x', Φ x y i = Φ x' y i)

def LocalCut (π : Order M) (Φ : X → Y → Fin M → K) : Prop :=
  ∃ cut, Forward π Φ cut ∨ Forward π (fun y x => Φ x y) cut

namespace Program
def indices (π : Order M) := List.ofFn (fun i => π.symm i)
def symbolic (p : Program M w) (i : Fin M) : Mat w (Poly M) :=
  (p.layer i).map (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i))
def poly (p : Program M w) : Poly M :=
  (p.left.map (MvPolynomial.C (σ := Fin M)) * ((indices p.pos).map p.symbolic).prod *
    p.right.map (MvPolynomial.C (σ := Fin M))) p.src p.dst
def atLayer (p : Program M w) (z : Fin M → K) (i : Fin M) : Mat w K :=
  (p.layer i).map (Polynomial.eval (z i))
def run (p : Program M w) (z : Fin M → K) (l : List (Fin M)) : Mat w K :=
  (l.map (p.atLayer z)).prod

lemma positive (p : Program M w) : 0 < w := Nat.zero_lt_of_lt p.src.isLt

lemma eval_symbolic (p : Program M w) (z : Fin M → K) (i : Fin M) :
    (MvPolynomial.eval z).mapMatrix (p.symbolic i) = p.atLayer z i := by
  have hc : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id K := by
    ext a
    exact MvPolynomial.eval_C a
  ext a b
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,symbolic,Matrix.map_apply,
    Polynomial.hom_eval₂,hc,MvPolynomial.eval_X,Polynomial.eval₂_id]
  rfl

lemma eval_poly (p : Program M w) (z : Fin M → K) :
    MvPolynomial.eval z p.poly =
      (p.left * p.run z (indices p.pos) * p.right) p.src p.dst := by
  have kc (A : Mat w K) :
      (MvPolynomial.eval z).mapMatrix (A.map MvPolynomial.C) = A := by
    ext a b
    exact MvPolynomial.eval_C _
  have el (l : List (Fin M)) :
      (MvPolynomial.eval z).mapMatrix (l.map p.symbolic).prod = p.run z l := by
    rw [map_list_prod,List.map_map,run]
    exact congrArg List.prod (List.map_congr_left fun i _ => p.eval_symbolic z i)
  change ((MvPolynomial.eval z).mapMatrix (p.left.map (MvPolynomial.C (σ := Fin M)) *
    ((indices p.pos).map p.symbolic).prod * p.right.map (MvPolynomial.C (σ := Fin M)))) p.src p.dst = _
  rw [map_mul,map_mul,kc,kc,el]

lemma run_append (p : Program M w) (z : Fin M → K) (l r : List (Fin M)) :
    p.run z (l ++ r) = p.run z l * p.run z r := by
  rw [run,List.map_append,List.prod_append]
  rfl

lemma run_congr (p : Program M w) {z z' : Fin M → K} {l : List (Fin M)}
    (h : ∀ i ∈ l, z i = z' i) : p.run z l = p.run z' l := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  simp only [atLayer,h i hi]

lemma index_early {π : Order M} {c : ℕ} {i : Fin M}
    (hi : i ∈ (indices π).take (c+1)) : (π i).val ≤ c := by
  unfold indices at hi
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
  rw [List.getElem_take,List.getElem_ofFn,Equiv.apply_symm_apply]
  simp only [List.length_take] at hj
  exact Nat.le_of_lt_succ (lt_of_lt_of_le hj (min_le_left _ _))

lemma index_late {π : Order M} {c : ℕ} {i : Fin M}
    (hi : i ∈ (indices π).drop (c+1)) : c < (π i).val := by
  unfold indices at hi
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
  rw [List.getElem_drop,List.getElem_ofFn,Equiv.apply_symm_apply]
  exact Nat.lt_of_succ_le (Nat.le_add_right _ _)

def table (p : Program M w) (Φ : X → Y → Fin M → K) : X → Y → K :=
  fun x y => MvPolynomial.eval (Φ x y) p.poly

lemma factor_forward [Nonempty X] [Nonempty Y] (p : Program M w)
    {Φ : X → Y → Fin M → K} {c : ℕ} (h : Forward p.pos Φ c) :
    ∃ a : Fin w → X → K, ∃ b : Fin w → Y → K,
      ∀ x y, p.table Φ x y = ∑ j, a j x * b j y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let l := (indices p.pos).take (c+1)
  let r := (indices p.pos).drop (c+1)
  refine ⟨fun j x => (p.left * p.run (Φ x y₀) l) p.src j,
    fun j y => (p.run (Φ x₀ y) r * p.right) j p.dst, ?_⟩
  intro x y
  have eL : p.run (Φ x y) l = p.run (Φ x y₀) l :=
    p.run_congr fun i hi => h.1 i (index_early hi) x y y₀
  have eR : p.run (Φ x y) r = p.run (Φ x₀ y) r :=
    p.run_congr fun i hi => h.2 i (index_late hi) y x x₀
  have e : p.run (Φ x y) (indices p.pos) = p.run (Φ x y₀) l * p.run (Φ x₀ y) r := by
    rw [← eL,← eR,← run_append,show l ++ r = _ from List.take_append_drop _ _]
  rw [table,eval_poly,e,← mul_assoc, mul_assoc (p.left * _),Matrix.mul_apply]

theorem factor [Nonempty X] [Nonempty Y] (p : Program M w)
    {Φ : X → Y → Fin M → K} (h : LocalCut p.pos Φ) :
    ∃ a : Fin w → X → K, ∃ b : Fin w → Y → K,
      ∀ x y, p.table Φ x y = ∑ j, a j x * b j y := by
  obtain ⟨c,h|h⟩ := h
  · exact p.factor_forward h
  · obtain ⟨a,b,e⟩ := p.factor_forward h
    refine ⟨b,a,fun x y => (e y x).trans ?_⟩
    exact sum_congr rfl fun _ _ => mul_comm _ _
end Program

/-- Lemma 5, matrix conclusion, in both orientations. No read-once assumption
on the *input data* of Φ is made. The formal variables are read in p.pos order. -/
theorem roabp_transfer [Fintype X] [Nonempty X] [Nonempty Y] (p : Program M w)
    {Φ : X → Y → Fin M → K} (h : LocalCut p.pos Φ) :
    rk (p.table Φ) ≤ w ∧ ∀ H : X → Y → K, rk (p.table Φ * H) ≤ w * rk H := by
  obtain ⟨a,b,e⟩ := p.factor h
  constructor
  · simpa only [Fintype.card_fin] using rk_factored _ a b e
  · intro H
    simpa only [Fintype.card_fin] using rk_factored_mul H _ a b e

/-- At a given placement, only selected X-slots can depend on X and only
selected Y-slots can depend on Y. All other physical variables are constant. -/
def Respects {b r : ℕ} (slot : (Fin b × Fin r) ↪ Fin M)
    (p q : Pool b r) (Φ : X → Y → Fin M → K) : Prop :=
  (∀ i, (¬ ∃ z, p.Own z ∧ slot z = i) → ∀ y x x', Φ x y i = Φ x' y i) ∧
  (∀ i, (¬ ∃ z, q.Own z ∧ slot z = i) → ∀ x y y', Φ x y i = Φ x y' i)

lemma forward_of_placement {b r d : ℕ} {slot : (Fin b × Fin r) ↪ Fin M}
    {p q : Pool b r} {Φ : X → Y → Fin M → K} {π : Order M}
    (h : Respects slot p q Φ) (hp : Pool.Early (position slot π) d p)
    (hq : Pool.Late (position slot π) d q) : Forward π Φ d := by
  constructor
  · intro i hi
    apply h.2
    rintro ⟨z,hz,rfl⟩
    exact (not_lt_of_ge hi) (hq z hz)
  · intro i hi
    apply h.1
    rintro ⟨z,hz,rfl⟩
    exact (not_lt_of_ge (hp z hz)) hi

lemma localCut_of_placement {b r : ℕ} {slot : (Fin b × Fin r) ↪ Fin M}
    {p q : Pool b r} {Φ : X → Y → Fin M → K} {π : Order M}
    (h : Respects slot p q Φ)
    (sep : Pool.Separated (position slot π) p q) : LocalCut π Φ := by
  obtain ⟨d,hpq|hqp⟩ := sep
  · exact ⟨d,.inl (forward_of_placement h hpq.1 hpq.2)⟩
  · exact ⟨d,.inr (forward_of_placement ⟨h.2,h.1⟩ hqp.1 hqp.2)⟩

/-- A family indexed by clause *occurrences*. An empty row contributes zero.
All widths are counted with multiplicity, even if two programs agree. -/
structure Certificate (M : ℕ) (E : Type) where
  count : E → ℕ
  width : (e : E) → Fin (count e) → ℕ
  prog : (e : E) → (j : Fin (count e)) → Program M (width e j)
  correction : Fin M → Poly M

def boolAx (i : Fin M) : Poly M := MvPolynomial.X i ^ 2 - MvPolynomial.X i
def evalTable (Φ : X → Y → Fin M → K) (f : Poly M) : X → Y → K :=
  fun x y => MvPolynomial.eval (Φ x y) f

namespace Certificate
variable {E : Type}

def coeff (p : Certificate M E) (e : E) : Poly M := ∑ j, (p.prog e j).poly
def Uses (p : Certificate M E) (orders : Finset (Order M)) : Prop :=
  ∀ e j, (p.prog e j).pos ∈ orders

variable [Fintype E]
def total (p : Certificate M E) : ℕ := ∑ e, ∑ j, p.width e j

/-- A formal polynomial identity. Neither the Boolean correction coefficients
nor the individual degrees of the univariate labels are restricted. -/
def IsIPS (p : Certificate M E) (f : E → Poly M) : Prop :=
  1 = (∑ e, p.coeff e * f e) + ∑ i, p.correction i * boolAx i

lemma pointwise {p : Certificate M E} {f : E → Poly M} (h : p.IsIPS f)
    (z : Fin M → K) :
    1 = ∑ e, ∑ j, MvPolynomial.eval z (p.prog e j).poly * MvPolynomial.eval z (f e) := by
  have hv := congrArg (MvPolynomial.eval z) h
  have hb (i : Fin M) : MvPolynomial.eval z (boolAx i) = 0 := by
    rw [boolAx,map_sub,map_pow,MvPolynomial.eval_X]
    exact (by decide : ∀ x : K, x^2 - x = 0) _
  simpa only [map_one,map_add,map_sum,map_mul,hb,mul_zero,sum_const_zero,add_zero,
    coeff,sum_mul] using hv

lemma table_identity {p : Certificate M E} {f : E → Poly M} (h : p.IsIPS f)
    (Φ : X → Y → Fin M → K) (H : X → Y → K) :
    H = ∑ e, ∑ j, (p.prog e j).table Φ * (H * evalTable Φ (f e)) := by
  funext x y
  calc
    H x y = 1 * H x y := (one_mul _).symm
    _ = _ := by
      rw [pointwise h (Φ x y)]
      simp only [Finset.sum_apply,sum_mul,Pi.mul_apply,Program.table,evalTable]
      refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
      ac_rfl

theorem ips_width_lower [Fintype X] [Nonempty X] [Nonempty Y] {p : Certificate M E}
    {f : E → Poly M} (h : p.IsIPS f) (Φ : X → Y → Fin M → K) (H : X → Y → K)
    {B : ℕ} (hcut : ∀ e j, LocalCut (p.prog e j).pos Φ)
    (hm : ∀ e, rk (H * evalTable Φ (f e)) ≤ B) :
    rk H ≤ p.total * B := by
  conv => lhs; rw [table_identity h Φ H]
  rw [total,sum_mul]
  refine (rk_sum _ _).trans (sum_le_sum fun e _ => ?_)
  rw [sum_mul]
  refine (rk_sum _ _).trans (sum_le_sum fun j _ => ?_)
  exact ((roabp_transfer _ (hcut e j)).2 _).trans (Nat.mul_le_mul_left _ (hm e))
end Certificate
end MultiOrder
end
end
