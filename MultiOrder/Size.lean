module
public import MultiOrder.Counts

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

open Real
variable {n m b : ℕ} {C α : ℝ}

def budget (C : ℝ) (b n : ℕ) := ⌊C * Real.logb 2 (2*(b:ℝ)*n)⌋₊
def U (α : ℝ) (b : ℕ) : ℝ := unitFactor ⌈α⌉₊ b
def K₁ (α C : ℝ) (b : ℕ) := 81 * (U α b)^2 * ((2*(b:ℝ))^C)^4
def K₂ (α C : ℝ) (b : ℕ) := 243 * (U α b)^3 * ((2*(b:ℝ))^C)^4

lemma units_factor_pos (hb : 1 ≤ b) (α : ℝ) : 0 < U α b := by
  unfold U unitFactor
  positivity

lemma order_scale (hb : 1 ≤ b) (hn : 0 < n) (hc : 0 < C) :
    (n:ℝ)^C ≤ 2*(2:ℝ)^(budget C b n) ∧
    (2:ℝ)^(budget C b n) ≤ ((2*(b:ℝ))^C)*(n:ℝ)^C := by
  let N : ℝ := 2*(b:ℝ)*n
  have bn : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have en : n ≤ N := by unfold N; nlinarith
  have hn1 := nn.trans en
  have hn0 : 0 < N := by linarith
  have hlog : 0 ≤ C * Real.logb 2 N :=
    mul_nonneg hc.le (Real.logb_nonneg (by norm_num) hn1)
  have e : (2:ℝ)^(C*Real.logb 2 N) = N^C := by
    rw [mul_comm,Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hn0]
  have up := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (Nat.floor_le hlog)
  rw [Real.rpow_natCast,e] at up
  have lo := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Nat.lt_floor_add_one (C*Real.logb 2 N)).le
  rw [e,Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one,mul_comm] at lo
  refine ⟨(Real.rpow_le_rpow (by positivity) en hc.le).trans lo,?_⟩
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact up

lemma power_split (C : ℝ) (hn : 0 < n) (j : ℕ) :
    (n:ℝ)^(4*C+(j:ℝ)) = ((n:ℝ)^C)^4 * (n:ℝ)^j := by
  rw [Real.rpow_add (by positivity),Real.rpow_natCast,
    show 4*C=C*((4:ℕ):ℝ) by norm_num; ring,
    Real.rpow_mul_natCast (by positivity)]

lemma draw_count (α : ℝ) (n : ℕ) : ⌊α*n⌋₊ ≤ ⌈α⌉₊ * n := by
  have e := Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.le_ceil α) (Nat.cast_nonneg n))
  rwa [← Nat.cast_mul,Nat.floor_natCast] at e

/-- Equations (14) and (15), with explicit constants and a matching lower bound on M. -/
theorem size_bounds (v : Base n ⌊α*n⌋₊ b) (hn : 0 < n) (hc : 0 < C) :
    let T := budget C b n
    (n:ℝ)^(4*C+2)/16 ≤ v.M T ∧
    (v.M T:ℝ) ≤ K₁ α C b * (n:ℝ)^(4*C+2) ∧
    (v.P T:ℝ) ≤ K₂ α C b * (n:ℝ)^(4*C+3) := by
  let T := budget C b n
  obtain ⟨h1,h2,h3⟩ := v.scale T hn
  obtain ⟨l,h⟩ := order_scale v.positive hn hc
  have u : (v.units:ℝ) ≤ U α b * n := by
    unfold U
    exact_mod_cast v.units_le (draw_count α n)
  have e2 : (n:ℝ)^(4*C+2) = ((n:ℝ)^C)^4 * (n:ℝ)^2 := by
    simpa using power_split C hn 2
  have e3 : (n:ℝ)^(4*C+3) = ((n:ℝ)^C)^4 * (n:ℝ)^3 := by
    simpa using power_split C hn 3
  dsimp only
  rw [e2,e3]
  have hu := units_factor_pos v.positive α
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ (2*(2:ℝ)^T)^4 * (n:ℝ)^2 /16 := by gcongr
      _ = (n:ℝ)^2 * ((2:ℝ)^T)^4 := by ring
      _ ≤ (v.M T:ℝ) := by exact_mod_cast h1
  · calc
      (v.M T:ℝ) ≤ 81*(v.units:ℝ)^2*((2:ℝ)^T)^4 := by exact_mod_cast h2
      _ ≤ 81*(U α b*n)^2*(((2*(b:ℝ))^C)*(n:ℝ)^C)^4 := by gcongr
      _ = _ := by unfold K₁; ring
  · calc
      (v.P T:ℝ) ≤ 243*(v.units:ℝ)^3*((2:ℝ)^T)^4 := by exact_mod_cast h3
      _ ≤ 243*(U α b*n)^3*(((2*(b:ℝ))^C)*(n:ℝ)^C)^4 := by gcongr
      _ = _ := by unfold K₂; ring

lemma convert_exponent {M : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hM : (M:ℝ) ≤ a * (n:ℝ)^c) :
    (a^(1/c))⁻¹ * (M:ℝ)^(1/c) ≤ (n:ℝ) := by
  rw [inv_mul_le_iff₀ (by positivity)]
  have h := Real.rpow_le_rpow (by positivity) hM (by positivity : 0 ≤ 1/c)
  rw [Real.mul_rpow ha.le (by positivity),one_div,
    Real.rpow_rpow_inv (by positivity) hc.ne'] at h
  simpa only [one_div] using h

end MultiOrder.Lift
end
end
