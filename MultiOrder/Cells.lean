module
public import MultiOrder.Virtual

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

abbrev Letter (b : ℕ) := Fin (2^b)
abbrev Data (n b : ℕ) := Word n (Letter b)
abbrev Input (n b : ℕ) := Bool × Fin n × Fin b
def steps (b : ℕ) := 3*b-1
abbrev Pattern (b : ℕ) := Fin (steps b+1) → Bool
def bits (b : ℕ) : Letter b ≃ (Fin b → Bool) :=
  Fintype.equivOfCardEq (by simp [Letter])

/-- The bit addresses number the three distinct variables of clause i,
each with b bit positions. -/
structure Base (n m b : ℕ) where
  F : CNF n m
  width : ∀ i, (F i).vars.card = 3
  ordinary : ∀ i, (F i).taut = false
  positive : 1 ≤ b
namespace Base
variable {n m b : ℕ} (v : Base n m b)

include v in
lemma steps_eq : steps b+1 = 3*b := by unfold steps; have := v.positive; omega
include v in
lemma steps_pos : 0 < steps b := by unfold steps; have := v.positive; omega

def addresses (i : Fin m) : Fin (steps b+1) ≃ (↥(v.F i).vars × Fin b) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
    Fintype.card_fin,v.width,v.steps_eq])
def key (i : Fin m) (j : Fin (steps b+1)) : Fin n × Fin b :=
  ((v.addresses i j).1.val,(v.addresses i j).2)
lemma key_inj (i : Fin m) : Function.Injective (v.key i) :=
  fun _ _ e => (v.addresses i).injective
    (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : Fin n × Fin b => z.2) e))

def pat (i : Fin m) (x : Data n b) : Pattern b :=
  fun j => bits b (x (v.key i j).1) (v.key i j).2
lemma pat_eq (i : Fin m) (x y : Data n b) :
    v.pat i x = v.pat i y ↔ ∀ j ∈ (v.F i).vars, x j = y j := by
  constructor
  · intro e j hj
    apply (bits b).injective
    funext l
    obtain ⟨a,ha⟩ := (v.addresses i).surjective (⟨j,hj⟩,l)
    simpa only [pat,key,ha] using congrFun e a
  · intro h
    funext a
    exact congrArg (fun x => bits b x (v.key i a).2)
      (h _ (v.addresses i a).1.property)

def compatible (i : Fin m) (x y : Data n b) : Prop :=
  ∀ j ∈ (v.F i).vars, eqBits x y j = bad (v.F i) j

/-- One index per distinct local pair, including the original clause index.
Existential witnesses for the extensions are proof-irrelevant. -/
def allowed (t : Fin m × Pattern b × Pattern b) : Prop :=
  ∃ x y : Data n b, v.compatible t.1 x y ∧ v.pat t.1 x = t.2.1 ∧ v.pat t.1 y = t.2.2
abbrev Cell := {t // v.allowed t}
abbrev Gate := v.Cell × Bool × Fin (steps b)
abbrev Single := Input n b ⊕ v.Gate
def q := Fintype.card v.Cell
def g := 2*v.q*steps b
def V := 2*b*n + 4*v.g
def units := 2*b*n + 2*v.g
def R := 5*v.g + v.q

lemma q_le : v.q ≤ m*(2^(3*b))^2 := by
  have h := Fintype.card_subtype_le v.allowed
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at h
  simp only [Pattern,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,v.steps_eq] at h
  rw [pow_two]
  exact h

lemma gate_count : Fintype.card v.Gate = v.g := by
  simp only [Gate,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,g,q]
  ring
lemma unit_count : Fintype.card (v.Single ⊕ v.Gate) = v.units := by
  rw [Fintype.card_sum,show Fintype.card v.Single = Fintype.card (Input n b) +
    Fintype.card v.Gate from Fintype.card_sum,v.gate_count]
  simp only [Input,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,units]
  ring
lemma node_count : Fintype.card (Node v.Single v.Gate) = v.V := by
  change Fintype.card (v.Single ⊕ (v.Gate × Fin 3)) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,show Fintype.card v.Single =
    Fintype.card (Input n b) + Fintype.card v.Gate from Fintype.card_sum,v.gate_count]
  simp only [Input,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,V]
  ring
lemma edge_count : Fintype.card (Edge v.Gate v.Cell) = v.R := by
  simp only [Edge,Fintype.card_sum,Fintype.card_prod,v.gate_count,Fintype.card_fin,
    Fintype.card_bool,R,q]
  ring

def mask (c : v.Cell) (x y : Data n b) : K :=
  Lift.ind (v.pat c.val.1 x = c.val.2.1 ∧ v.pat c.val.1 y = c.val.2.2)

lemma valid_mask (c : v.Cell) : CellOrZero v.F (v.mask c) := by
  obtain ⟨a,d,h,ha,hd⟩ := c.property
  refine .inr ⟨c.val.1,a,d,h,?_⟩
  funext x y
  rw [mask, ← ha, ← hd, pat_eq,pat_eq]
  unfold cell Lift.ind
  split_ifs <;> first | rfl | simp_all

lemma covered (x y : Data n b) (i : Fin m) (h : v.compatible i x y) :
    ∃ c : v.Cell, v.mask c x y = 1 :=
  ⟨⟨(i,v.pat i x,v.pat i y),x,y,h,rfl,rfl⟩,ind_true ⟨rfl,rfl⟩⟩

def word (x y : Data n b) (s : Bool) := if s then y else x
def data (x y : Data n b) (j : Input n b) : Prop :=
  bits b (word x y j.1 j.2.1) j.2.2 = true
def decode (z : Input n b → Prop) (s : Bool) : Data n b :=
  fun i => (bits b).symm fun l => decide (z (s,i,l))
lemma decode_all (z : Input n b → Prop) :
    data (decode z false) (decode z true) = z := by
  funext j
  rcases j with ⟨s,i,l⟩
  cases s <;> simp [data,word,decode]

end Base

end MultiOrder.Lift
end
end
