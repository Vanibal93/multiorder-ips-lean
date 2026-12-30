module
public import MultiOrder.Transfer
public import SemanticD4.Main

/-! Finite and probabilistic consequences of Milestone A. The remaining
construction obligation is isolated in Realizes. No existence of the physical
lift, or soundness or size of such a lift, is postulated by this file. -/
@[expose] public section
noncomputable section
open Finset Filter Topology SemanticD4Core SemanticD4Core.D4
namespace MultiOrder

variable {n m s k u T M : ℕ} {c : ℝ} {A E : Type} [DecidableEq A]
abbrev Slots (u T : ℕ) := Fin (u*2^T) × Fin (3*2^T)
abbrev Selection (u T : ℕ) := Pool (u*2^T) (3*2^T)

/-- Each evaluated axiom vanishes or equals a cell compatible with a specific
indexed clause of F. An upper bound does not require uniqueness of that cell. -/
def CellOrZero (F : CNF n m) (G : Word n A → Word n A → K) : Prop :=
  G = 0 ∨ ∃ (i : Fin m) (x y : Word n A),
    (∀ j ∈ (F i).vars, eqBits x y j = bad (F i) j) ∧ G = cell (F i).vars x y

/-- The semantic interface to Sections 4–6. Quantification is over every
admissible pair of selections. The predicates mention no programs or ranks. -/
def Realizes (A : Type) [DecidableEq A] (F : CNF n m)
    (slot : Slots u T ↪ Fin M) (f : E → Poly M) : Prop :=
  ∀ p q : Selection u T, p.Size u 3 → q.Size u 3 → Disjoint p.blocks q.blocks →
    ∃ Φ : Word n A → Word n A → Fin M → K, Respects slot p q Φ ∧
      ∀ e, CellOrZero F (evalTable Φ (f e))

theorem finite_multiorder_bridge [Fintype A] [Fintype E] (o : A) {F : CNF n m}
    (he : Expands F s c) (hk : k+1 ≤ D c s) (hn : 0 < n) (hw : 3 ≤ k)
    (h3 : ∀ i, (F i).vars.card = 3) (ha : ∀ i, (F i).taut = false)
    (hu : 0 < u) (ht : 0 < T) {slot : Slots u T ↪ Fin M} {f : E → Poly M}
    (lift : Realizes A F slot f) (orders : Finset (Order M)) (small : orders.card ≤ T)
    (p : Certificate M E) (uses : p.Uses orders) (ips : p.IsIPS f) :
    (Fintype.card A - 1)^n ≤ p.total * (2^(n-3) * (Fintype.card A)^(n-k-1)) := by
  have : Nonempty A := ⟨o⟩
  have wd : WidthLe F k := fun i => (h3 i).le.trans hw
  obtain ⟨hs,_,_,drop⟩ := dual_poly_degree_drop he hk hn wd ha
  let h := dual (functional F s k)
  obtain ⟨x,y,hx,hy,dis,sep⟩ := block_medians hu ht slot orders small
  obtain ⟨Φ,resp,masks⟩ := lift x y hx hy dis
  refine (eq_rank_lower o h hs).trans
    (Certificate.ips_width_lower ips Φ _ (fun e j =>
      localCut_of_placement resp (sep _ (uses e j))) ?_)
  intro e
  rcases masks e with hz|⟨i,v,w,hb,heq⟩
  · rw [hz,mul_zero,rk_zero]
    exact Nat.zero_le _
  · rw [heq]
    exact (eq_mask_ranks o h hs (F i).vars (h3 i) _ (drop i).2).2 v w hb

/-- Choosing b large makes the integer bound at least 2^n. This uses
Q-1 ≥ 2^(b-1), a deliberately coarse version of the manuscript's (7). -/
lemma power_lower {b W : ℕ} (hb : 1 ≤ b) (hd : k+1 ≤ n) (hg : 3*n ≤ b*(k+1))
    (hm : (2^b-1)^n ≤ W * (2^(n-3) * (2^b)^(n-k-1))) :
    2^n ≤ W := by
  have h1 : 2^(b-1) ≤ (2:ℕ)^b - 1 := by
    have hl : 2^b = (2:ℕ)^(b-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel hb]
    have hp : 0 < (2:ℕ)^(b-1) := by positivity
    omega
  have h2 : n + ((n-3) + b*(n-k-1)) ≤ (b-1)*n := by
    have h3 : b*(n-k-1) + b*(k+1) = b*n := by
      rw [← Nat.mul_add,show n-k-1+(k+1)=n by omega]
    have h4 : (b-1)*n + n = b*n := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hb]
    omega
  have bound : 2^n * (2^(n-3) * (2^b)^(n-k-1)) ≤
      W * (2^(n-3) * (2^b)^(n-k-1)) := by
    refine le_trans ?_ ((Nat.pow_le_pow_left h1 n).trans hm)
    rw [← pow_mul,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h2
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

/-- The expansion radius γ is fixed before any formula is drawn. -/
lemma eventual_parameters {γ : ℝ} (hg : 0 < γ) (h1 : γ ≤ 1) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ᶠ n : ℕ in atTop,
      let k := ⌊γ/8*n⌋₊
      3 ≤ k ∧ k+1 ≤ n ∧ k+1 ≤ D (deltaB 3) ⌊γ*n⌋₊ ∧ 3*n ≤ b*(k+1) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (3/(γ/8))
  have hb0 : 0 < b := by exact_mod_cast (lt_trans (by positivity) hb : (0:ℝ) < b)
  refine ⟨b,hb0,?_⟩
  filter_upwards [(floor_limit (by positivity : 0 < γ/8)).eventually (eventually_ge_atTop 3),
    (linear_limit hg).eventually (eventually_ge_atTop 8)] with n hk hh
  have hlo := Nat.floor_le (by positivity : 0 ≤ γ/8*n)
  have hhi := Nat.lt_floor_add_one (γ*n)
  have hle := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) n)
  have hb1 := mul_le_mul_of_nonneg_right
    ((div_lt_iff₀ (by positivity : 0 < γ/8)).mp (show (3:ℝ)/(γ/8) < b from hb)).le
    (Nat.cast_nonneg (α:=ℝ) n)
  have hb2 := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (γ/8*n)).le
    (Nat.cast_nonneg (α:=ℝ) b)
  refine ⟨hk,?_,Nat.le_floor ?_,?_⟩
  · have hlt : (⌊γ/8*n⌋₊:ℝ)+1 ≤ n := by linarith
    exact_mod_cast hlt
  · rw [show deltaB 3 = 3/4 by norm_num [deltaB]]
    push_cast
    linarith
  · have hi : 3*(n:ℝ) ≤ b*((⌊γ/8*n⌋₊:ℝ)+1) := by linarith
    exact_mod_cast hi

/-- All order families are quantified after fixing the base formula. This is
explicitly an implication for each candidate f satisfying the placement interface.
It does not assert that a particular f exists or has bounded size or width. -/
def PlacementBound (b : ℕ) (F : CNF n m) : Prop :=
  ∀ (u T M P : ℕ), 0 < u → 0 < T →
    ∀ (slot : Slots u T ↪ Fin M) (f : Fin P → Poly M),
    Realizes (Fin (2^b)) F slot f →
    ∀ orders : Finset (Order M), orders.card ≤ T →
    ∀ p : Certificate M (Fin P), p.Uses orders → p.IsIPS f → 2^n ≤ p.total

/-- Consequence of M4's exact sampling theorem, conditional only on the
semantic interface in PlacementBound. The constant b works for all T at once.
The unconditional lift construction is outside this theorem. -/
theorem random_placement_bound {α : ℝ} (ha : Real.log 2 / Real.log (8/7) < α) :
    ∃ b : ℕ, 1 ≤ b ∧ Tendsto (fun n : ℕ => chance (fun z : Panel n ⌊α*n⌋₊ 3 =>
      Unsat (formula z) ∧ PlacementBound b (formula z))) atTop (𝓝 1) := by
  rw [← threshold_three] at ha
  obtain ⟨γ,hg,h1,ht⟩ := unsat_and_expansion (ℓ := 3) le_rfl ha
  obtain ⟨b,hb,hpar⟩ := eventual_parameters hg h1
  let Evt (n : ℕ) (z : Panel n ⌊α*n⌋₊ 3) :=
    Unsat (formula z) ∧ LocalExpansion (formula z) ⌊γ*n⌋₊ 3
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Fintype.card (Panel n ⌊α*n⌋₊ 3) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact panel_pos _ hn
  have he : Likely Evt := by
    have ht' := (tendsto_const_nhds (x := (1:ℝ))).sub ht
    rw [sub_self] at ht'
    apply ht'.congr'
    filter_upwards [hpos] with n hn
    exact (chance_not (Evt n) hn).symm
  refine ⟨b,hb,?_⟩
  refine Likely.to_one (he.transfer ?_) hpos
  filter_upwards [hpar,eventually_gt_atTop 0] with n hpar' hn
  obtain ⟨hk,hkn,hkd,hg'⟩ := hpar'
  intro z hz
  refine ⟨hz.1,?_⟩
  intro u T M P hu hT slot f lift orders sm p uses ips
  let o : Fin (2^b) := ⟨0,by positivity⟩
  have hr := finite_multiorder_bridge o hz.2.2 hkd hn hk (uniform_width z)
    (fun _ => rfl) hu hT lift orders sm p uses ips
  rw [Fintype.card_fin] at hr
  exact power_lower hb hkn hg' hr

end MultiOrder
end
end
