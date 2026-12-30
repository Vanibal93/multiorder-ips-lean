module
public import MultiOrder.Circuit

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def slotsPer (T : ℕ) := 3*2^T

namespace Base
variable {n m b : ℕ} (v : Base n m b) (T : ℕ)

def B := v.units * 2^T
def L := v.B T * slotsPer T
def M := countM v.V (v.L T)
def P := countP v.V v.units v.g v.R (v.B T) (slotsPer T) (v.L T)

abbrev PV := PH v.Single v.Gate v.units T (v.L T - 1)
abbrev PI := Index v.Single v.Gate (Edge v.Gate v.Cell) (v.B T) (slotsPer T) (v.L T - 1)

lemma units_pos (hn : 0 < n) : 0 < v.units := by
  have hb := v.positive
  unfold units
  positivity
lemma slot_count : Fintype.card (Slots v.units T) = v.L T := by
  simp only [Slots,Fintype.card_prod,Fintype.card_fin,L,B,slotsPer]
lemma slots_pos (hn : 0 < n) : 0 < v.L T := by
  have hu := v.units_pos hn
  unfold L B slotsPer
  positivity

lemma physical_vars : Fintype.card (v.PV T) = v.M T := by
  have h := var_count (A := v.Single) (G := v.Gate) (B := v.B T)
    (S := slotsPer T) (k := v.L T-1) rfl
  rw [v.node_count] at h
  exact h
lemma physical_rows : Fintype.card (v.PI T) = v.P T := by
  have h := row_count (A := v.Single) (G := v.Gate) (E := Edge v.Gate v.Cell)
    (B := v.B T) (S := slotsPer T) (k := v.L T-1) rfl
  rw [v.node_count,v.unit_count,v.gate_count,v.edge_count] at h
  exact h

def slotOrder (hn : 0 < n) : Fin (v.L T-1+1) ≃ Slots v.units T :=
  (Fintype.equivFinOfCardEq ((v.slot_count T).trans
    (Nat.sub_add_cancel (v.slots_pos T hn)).symm)).symm
def vars := Fintype.equivFinOfCardEq (v.physical_vars T)
def rows := (Fintype.equivFinOfCardEq (v.physical_rows T)).symm
def slot : Slots v.units T ↪ Fin (v.M T) := slotsIn (v.vars T)
def cnf (hn : 0 < n) : Fin (v.P T) → Row (Fin (v.M T)) :=
  printed (v.slotOrder T hn) v.net.wire (v.vars T) (v.rows T)

lemma exact_pin (hn : 0 < n) : Exact (v.slot T) (v.cnf T hn) v.mask := by
  exact exact_evaluation (v.slotOrder T hn) (v.net.simple v.good) (v.vars T) (v.rows T)
    v.unit_count v.values_local (fun x y => v.net.triples _ (v.computes (data x y)))
    (cross v.Gate v.Cell) v.mask v.values_cross
    (fun e ne x y => v.net.noncross _ (v.computes (data x y)) e ne)
end Base

/-- Sections 4–6 and the clause part of Lemma 5. Counts include all clause
occurrences and the two orientations of each physical pair. The result is
independent of the later choice of variable orders. -/
theorem virtual_and_physical_lift {n m b : ℕ} (v : Base n m b) (T : ℕ) (hn : 0 < n) :
    Fintype.card v.Gate = v.g ∧
    Fintype.card (Node v.Single v.Gate) = v.V ∧
    Fintype.card (v.Single ⊕ v.Gate) = v.units ∧
    Fintype.card (Edge v.Gate v.Cell) = v.R ∧
    Fintype.card (v.PV T) = v.M T ∧ Fintype.card (v.PI T) = v.P T ∧
    Width3 (v.cnf T hn) ∧ (Unsat v.F → Refuted (v.cnf T hn)) ∧
    (∀ p : Node v.Single v.Gate → Slots v.units T, Legal p →
      Function.Injective (first p v.net.wire)) ∧
    Exact (v.slot T) (v.cnf T hn) v.mask ∧
    Realizes (Letter b) v.F (v.slot T) (clausePoly ∘ v.cnf T hn) := by
  have hw := v.net.simple v.good
  have h := v.exact_pin T hn
  exact ⟨v.gate_count,v.node_count,v.unit_count,v.edge_count,
    v.physical_vars T,v.physical_rows T,
    printed_width (v.slotOrder T hn) (v.vars T) (v.rows T) v.net.wire,
    fun hu => printed_unsat (v.slotOrder T hn) hw (v.vars T) (v.rows T) (v.virtual_unsat hu),
    fun _ hp => active_injective hp hw,h,h.realizes v.valid_mask⟩

end MultiOrder.Lift
end
end
