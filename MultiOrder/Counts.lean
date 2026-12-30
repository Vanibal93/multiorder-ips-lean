module
public import MultiOrder.Construction
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

/-- A deliberately loose bound, valid also when C < 1. -/
lemma count_bounds {u V g R B S L : ℕ} (hu : 1 ≤ u) (hs : 1 ≤ S)
    (hb : u ≤ B) (hsb : S ≤ 3*B) (hl : L = B*S) (hl2 : 2 ≤ L)
    (hv : V ≤ 2*u) (hg : g ≤ u) (hr : R ≤ 6*u) :
    L^2 ≤ countM V L ∧ countM V L ≤ 9*L^2 ∧
    countP V u g R B S L ≤ 27*u*L^2 := by
  have hul : u ≤ L := hb.trans (by rw [hl]; exact Nat.le_mul_of_pos_right _ hs)
  have hll : L ≤ L^2 := by nlinarith
  have h1 : 1 ≤ L^2 := by omega
  have hu1 : L^2 ≤ u*L^2 := Nat.le_mul_of_pos_left _ hu
  have h2 : L-1 ≤ L := by omega
  have h3 : L-S+1 ≤ L := by omega
  have h4 : u*S ≤ L := hl ▸ Nat.mul_le_mul_right _ hb
  have h5 : V ≤ 2*L := by omega
  have h6 : R+4 ≤ 10*u := by omega
  refine ⟨?_,?_,?_⟩
  · unfold countM
    have lo := Nat.mul_le_mul_left (4*L) (show L ≤ 2*(L-1) by omega)
    nlinarith [Nat.zero_le (V * L),Nat.zero_le (V*(L-1))]
  · unfold countM
    calc
      _ ≤ L^2 + (2*L)*L + (2*L)*L + 4*L*L := by gcongr
      _ = 9*L^2 := by ring
  · have row : L.choose 2 + 3*(L-1) + 1 ≤ 5*L^2 := by
      have := Nat.choose_le_pow L 2
      omega
    have hblock : B * S.choose 3 ≤ 3*u*L^2 := by
      calc
        _ ≤ B*S^3 := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
        _ = (B*S^2)*S := by ring
        _ ≤ (B*S^2)*(3*B) := Nat.mul_le_mul_left _ hsb
        _ = 3*L^2 := by rw [hl]; ring
        _ ≤ _ := by nlinarith
    have hreps : u.choose 2*L*S ≤ u*L^2 := by
      calc
        _ ≤ u^2*L*S := by gcongr; exact Nat.choose_le_pow _ _
        _ = u*L*(u*S) := by ring
        _ ≤ u*L*L := Nat.mul_le_mul_left _ h4
        _ = _ := by ring
    unfold countP
    calc
      _ ≤ 3*u*L^2 + 2*u*(5*L^2) + 3*u*L*L + u*L^2 + (10*u)*L*L := by gcongr
      _ = _ := by ring

def unitFactor (a b : ℕ) := 2*b + 4*a*(2^(3*b))^2*steps b

namespace Base
variable {n m b : ℕ} (v : Base n m b)

lemma units_le {a : ℕ} (hm : m ≤ a*n) : v.units ≤ unitFactor a b * n := by
  unfold units g unitFactor
  calc
    _ ≤ 2*b*n+2*(2*(a*n*(2^(3*b))^2)*steps b) := by
      have hq := v.q_le.trans (Nat.mul_le_mul_right _ hm)
      gcongr
    _ = _ := by ring

lemma scale (T : ℕ) (hn : 0 < n) :
    n^2*(2^T)^4 ≤ v.M T ∧ v.M T ≤ 81*v.units^2*(2^T)^4 ∧
    v.P T ≤ 243*v.units^3*(2^T)^4 := by
  have hu := v.units_pos hn
  have ha : n ≤ v.units := by
    have hb := v.positive
    unfold units
    nlinarith
  have hq : v.q ≤ v.g := by
    unfold g
    have h := v.steps_pos
    nlinarith
  have hg : v.g ≤ v.units := by unfold units; omega
  have hv : v.V ≤ 2*v.units := by unfold V units; omega
  have hr : v.R ≤ 6*v.units := by unfold R; omega
  have hb : v.units ≤ v.B T := Nat.le_mul_of_pos_right _ (by positivity)
  have hs : 3 ≤ slotsPer T := Nat.le_mul_of_pos_right _ (by positivity)
  have hsb : slotsPer T ≤ 3*v.B T := Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ hu)
  have hl : 2 ≤ v.L T := by
    unfold L
    exact le_trans (show 2 ≤ slotsPer T by omega) (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨lo,hi,hp⟩ := count_bounds hu (show 1 ≤ slotsPer T by omega) hb hsb
    (rfl : v.L T = v.B T * slotsPer T) hl hv hg hr
  have e : v.L T ^ 2 = 9*v.units^2*(2^T)^4 := by unfold L B slotsPer; ring
  rw [e] at lo hi hp
  refine ⟨le_trans ?_ lo,hi.trans ?_,hp.trans ?_⟩
  · gcongr
    nlinarith
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
end Base

end MultiOrder.Lift
end
end
