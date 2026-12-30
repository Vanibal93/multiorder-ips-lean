module
public import MultiOrder.Size

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

open Filter Topology
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Empty coefficients are allowed. No family of zero permitted orders
can supply a certificate, including one with arbitrary Boolean corrections. -/
lemma empty_orders {M P : ℕ} {p : Certificate M (Fin P)} {f : Fin P → Poly M}
    (hu : p.Uses ∅) (hp : p.IsIPS f) : False := by
  have h := Certificate.pointwise hp (fun _ => 0)
  have z (i) : IsEmpty (Fin (p.count i)) :=
    ⟨fun j => (notMem_empty _) (hu i j)⟩
  have aux (i : Fin P) (g : Fin (p.count i) → K) : (∑ j, g j) = 0 := by
    have := z i
    exact Fintype.sum_empty g
  simp only [aux,sum_const_zero] at h
  exact one_ne_zero h

/-- No semantic assumptions remain. All programs are charged by occurrence. -/
lemma all_lists {n m b T : ℕ} (v : Base n m b) (hn : 0 < n)
    (hp : PlacementBound b v.F)
    (orders : List (Order (v.M T))) (ht : orders.length ≤ T)
    (p : Certificate (v.M T) (Fin (v.P T)))
    (hu : p.Uses orders.toFinset) (hi : p.IsIPS (clausePoly ∘ v.cnf T hn)) :
    2^n ≤ p.total := by
  by_cases t : 0 < T
  · have h := virtual_and_physical_lift v T hn
    obtain ⟨_,_,_,_,_,_,_,_,_,_,lift⟩ := h
    exact hp v.units T _ _ (v.units_pos hn) t _ _ lift orders.toFinset
      (orders.toFinset_card_le.trans ht) p hu hi
  · have ho : orders = [] := List.length_eq_zero_iff.mp (by omega)
    subst orders
    exact (empty_orders (by simpa using hu) hi).elim

/-- The lift is fixed as an indexed CNF before any orders or proofs.
The first inequality on M also formalizes the lower half of Θ.
The symbol c' measures the exponent in physical variables. -/
def Outcome {n m : ℕ} (F : CNF n m) (C : ℝ) (b : ℕ) (c k₁ k₂ c' : ℝ) : Prop :=
  Unsat F ∧ ∃ (v : Base n m b) (hn : 0 < n), v.F = F ∧
    let T := budget C b n
    let M := v.M T
    let P := v.P T
    let f := v.cnf T hn
    Width3 f ∧ Refuted f ∧
    (n:ℝ)^(4*C+2)/16 ≤ M ∧ (M:ℝ) ≤ k₁*(n:ℝ)^(4*C+2) ∧
    (P:ℝ) ≤ k₂*(n:ℝ)^(4*C+3) ∧
    ∀ orders : List (Order M), orders.length ≤ T →
    ∀ p : Certificate M (Fin P), p.Uses orders.toFinset →
      p.IsIPS (clausePoly ∘ f) →
        (2:ℝ)^(c'*(M:ℝ)^(1/(4*C+2))) ≤ (2:ℝ)^(c*n) ∧
        (2:ℝ)^(c*n) ≤ (p.total:ℝ)

lemma outcome_of_bound {α C : ℝ} {n b : ℕ} (hb : 1 ≤ b) (hc : 0 < C)
    (hn : 0 < n) (z : Panel n ⌊α*n⌋₊ 3) (hu : Unsat (formula z))
    (hp : PlacementBound b (formula z)) :
    Outcome (formula z) C b 1 (K₁ α C b) (K₂ α C b) ((K₁ α C b)^(1/(4*C+2)))⁻¹ := by
  let v : Base n ⌊α*n⌋₊ b := ⟨formula z,uniform_width z,fun _ => rfl,hb⟩
  let T := budget C b n
  obtain ⟨_,_,_,_,_,_,hw,hs,_,_,_⟩ := virtual_and_physical_lift v T hn
  obtain ⟨lo,hM,hP⟩ := size_bounds (α := α) v hn hc
  refine ⟨hu,v,hn,rfl,hw,hs hu,lo,hM,hP,?_⟩
  intro orders ho p uses ips
  have low := all_lists v hn hp orders ho p uses ips
  have ha := units_factor_pos hb α
  have hk : 0 < K₁ α C b := by unfold K₁; positivity
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    rw [one_mul]
    exact convert_exponent hk (by positivity) hM
  · rw [one_mul,Real.rpow_natCast]
    exact_mod_cast low

/-- Theorem 1 for independent, uniformly signed triples drawn with replacement.
The only parameters are the order multiplier and the clause density. -/
theorem main_multiorder_roabp_ips (C α : ℝ) (hC : 0 < C)
    (hα : Real.log 2 / Real.log (8/7) < α) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ c k₁ k₂ c' : ℝ,
      0 < c ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < c' ∧
      Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ 3 =>
        Outcome (formula z) C b c k₁ k₂ c')) atTop (𝓝 1) := by
  obtain ⟨b,hb,base⟩ := random_placement_bound hα
  have ha := units_factor_pos hb α
  have h1 : 0 < K₁ α C b := by unfold K₁; positivity
  have h2 : 0 < K₂ α C b := by unfold K₂; positivity
  refine ⟨b,hb,1,K₁ α C b,K₂ α C b,((K₁ α C b)^(1/(4*C+2)))⁻¹,
    one_pos,h1,h2,by positivity,?_⟩
  have hn : ∀ᶠ n : ℕ in atTop, 0 < Fintype.card (Panel n ⌊α*n⌋₊ 3) := by
    filter_upwards [eventually_ge_atTop 3] with n h
    exact panel_pos _ h
  let OK (n : ℕ) (z : Panel n ⌊α*n⌋₊ 3) :=
    Unsat (formula z) ∧ PlacementBound b (formula z)
  have h : Likely OK := by
    have t := (tendsto_const_nhds (x := (1:ℝ))).sub base
    rw [sub_self] at t
    apply t.congr'
    filter_upwards [hn] with n hn'
    exact (chance_not (OK n) hn').symm
  refine Likely.to_one (h.transfer ?_) hn
  filter_upwards [eventually_gt_atTop 0] with n hpos
  exact fun z hz => outcome_of_bound hb hC hpos z hz.1 hz.2

end MultiOrder.Lift
end
end
