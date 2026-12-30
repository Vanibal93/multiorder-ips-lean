module
public import MultiOrder.Layout

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

abbrev Dist (Z : Type) := {z : Z × Z // z.1 ≠ z.2}
abbrev Flag (B S : ℕ) := Dist (Grid B S) × Bool × Bool
abbrev Phys (A G : Type) (B S k : ℕ) :=
  Grid B S ⊕ (Node A G × Grid B S) ⊕ (Node A G × Fin k) ⊕ Flag B S

/-- Bad ordered choices for two ports: the same slot, or different blocks. -/
abbrev BadPair (B S : ℕ) := Grid B S ⊕ (Dist (Fin B) × Fin S × Fin S)
abbrev Index (A G E : Type) [Fintype A] [Fintype G] (B S k : ℕ) :=
  (Fin B × Pick (Fin S) 3) ⊕
  (Node A G × Pick (Grid B S) 2) ⊕
  (Node A G × Fin k × Fin 3) ⊕
  Node A G ⊕
  (G × Pick (Fin 3) 2 × BadPair B S) ⊕
  (Pick (A ⊕ G) 2 × Fin B × Fin S × Fin S) ⊕
  (Flag B S ⊕ (E × Dist (Grid B S)))

variable {Z A G E : Type} {B S k : ℕ}
def sel (a : Node A G) (i : Grid B S) : Phys A G B S k := .inr (.inl (a,i))
def aux (a : Node A G) (j : Fin k) : Phys A G B S k := .inr (.inr (.inl (a,j)))
def flag (f : Flag B S) : Phys A G B S k := .inr (.inr (.inr f))
def body (d : Flag B S) : Row (Phys A G B S k) :=
  [(flag d,false),(.inl d.1.val.1,d.2.1),(.inl d.1.val.2,d.2.2)]
def addr (e : Bin (Node A G)) (ij : Dist (Grid B S)) : Flag B S := (ij,e.1.2,e.2.2)
def trigger (e : Bin (Node A G)) (ij : Dist (Grid B S)) : Row (Phys A G B S k) :=
  [(sel e.1.1 ij.val.1,false),(sel e.2.1 ij.val.2,false),(flag (addr e ij),true)]

def both (v w : Z) : Row Z := [(v,false),(w,false)]
def orRow (a b z : Z) (t : Fin 3) : Row Z :=
  if t = 0 then [(a,false),(z,true)] else
  if t = 1 then [(b,false),(z,true)] else [(a,true),(b,true),(z,false)]

lemma or_hits (x : Z → Prop) (a b z : Z) :
    (∀ t, hits x (orRow a b z t)) ↔ (x z ↔ x a ∨ x b) := by
  constructor
  · intro h
    have u := h 0
    have v := h 1
    have w := h 2
    simp [orRow] at u v w
    tauto
  · intro h t
    unfold orRow
    split
    · simp; tauto
    · split <;> simp <;> tauto

def before (a : Fin (k+1) → Z) (b : Fin k → Z) (j : Fin k) : Z :=
  if h : j.val = 0 then a 0 else b ⟨j.val-1,by omega⟩
def finalVar (a : Fin (k+1) → Z) (b : Fin k → Z) : Z :=
  if h : 0 < k then b ⟨k-1,by omega⟩ else a 0
lemma before_apply {W : Type} (f : Z → W) (a : Fin (k+1) → Z) (b : Fin k → Z)
    (j : Fin k) : f (before a b j) = before (f ∘ a) (f ∘ b) j := by
  unfold before
  split <;> rfl
lemma final_apply {W : Type} (f : Z → W) (a : Fin (k+1) → Z) (b : Fin k → Z) :
    f (finalVar a b) = finalVar (f ∘ a) (f ∘ b) := by
  unfold finalVar
  split <;> rfl

def exclude (p : BadPair B S) : Grid B S × Grid B S :=
  match p with
  | .inl i => (i,i)
  | .inr (d,x,y) => ((d.val.1,x),(d.val.2,y))

def tripRow (i : Fin B) (p : Pick (Fin S) 3) : Row (Phys A G B S k) :=
  p.val.toList.map fun j => (.inl (i,j),true)
lemma trip_hits (x : Phys A G B S k → Prop) (i : Fin B) (p : Pick (Fin S) 3) :
    hits x (tripRow i p) ↔ ∃ j ∈ p.val, x (.inl (i,j)) := by
  simp [hits,tripRow]
def rowInputs (σ : Fin (k+1) ≃ Grid B S) (a : Node A G) (i : Fin (k+1)) :
    Phys A G B S k := sel a (σ i)
def nextRow (σ : Fin (k+1) ≃ Grid B S) (a : Node A G) (j : Fin k) (t : Fin 3) :
    Row (Phys A G B S k) := orRow (before (rowInputs σ a) (aux a) j)
      (rowInputs σ a j.succ) (aux a j) t
def endRow (σ : Fin (k+1) ≃ Grid B S) (a : Node A G) : Row (Phys A G B S k) :=
  [(finalVar (rowInputs σ a) (aux a),true)]
def portRow (g : G) (t : Pick (Fin 3) 2) (p : BadPair B S) : Row (Phys A G B S k) :=
  both (sel (.inr (g,pairAt t 0)) (exclude p).1) (sel (.inr (g,pairAt t 1)) (exclude p).2)

variable [Fintype A] [Fintype G]
def repRow (p : Pick (A ⊕ G) 2) (i : Fin B) (j l : Fin S) : Row (Phys A G B S k) :=
  both (sel (rep (pairAt p 0)) (i,j)) (sel (rep (pairAt p 1)) (i,l))

/-- The seven families of (15), with prefix gates and their final units split. -/
def physical (σ : Fin (k+1) ≃ Grid B S) (w : E → Bin (Node A G)) :
    Index A G E B S k → Row (Phys A G B S k) :=
  Sum.elim (fun (i,p) => tripRow i p) <|
  Sum.elim (fun (a,p) => both (sel a (pairAt p 0)) (sel a (pairAt p 1))) <|
  Sum.elim (fun (a,j,t) => nextRow σ a j t) <|
  Sum.elim (fun a => endRow σ a) <|
  Sum.elim (fun (g,t,p) => portRow g t p) <|
  Sum.elim (fun (p,i,j,l) => repRow p i j l) <|
  Sum.elim body (fun (e,ij) => trigger (w e) ij)

lemma families {R : Row (Phys A G B S k) → Prop}
    (σ : Fin (k+1) ≃ Grid B S) (w : E → Bin (Node A G)) :
    (∀ i, R (physical σ w i)) ↔
    (∀ i p, R (tripRow i p)) ∧
    (∀ a p, R (both (sel a (pairAt p 0)) (sel a (pairAt p 1)))) ∧
    (∀ a j t, R (nextRow σ a j t)) ∧
    (∀ a, R (endRow σ a)) ∧
    (∀ g t p, R (portRow g t p)) ∧
    (∀ p i j l, R (repRow p i j l)) ∧
    (∀ d, R (body d)) ∧ (∀ e ij, R (trigger (w e) ij)) := by
  simp only [physical,Sum.forall,Prod.forall,Sum.elim_inl,Sum.elim_inr]

lemma physical_width (σ : Fin (k+1) ≃ Grid B S) (w : E → Bin (Node A G)) :
    ∀ i, (physical σ w i).length ≤ 3 := by
  apply (families (R := fun r => r.length ≤ 3) σ w).mpr
  refine ⟨fun i p => ?_,fun _ _ => by simp [both],fun a j t => ?_,
    fun _ => by simp [endRow], fun _ _ _ => by simp [portRow,both],
    fun _ _ _ _ => by simp [repRow,both],fun _ => by simp [body],
    fun _ _ => by simp [trigger]⟩
  · simp [tripRow,pick_size]
  · unfold nextRow orRow
    split
    · simp
    · split <;> simp

def countM (V L : ℕ) := L + V*L + V*(L-1) + 4*L*(L-1)
def countP (V u g R B S L : ℕ) :=
  B*S.choose 3 + V*(L.choose 2 + 3*(L-1) + 1) + 3*g*L*(L-S+1) +
    u.choose 2 * L*S + (R+4)*L*(L-1)

lemma count_dist (Z : Type) [Fintype Z] [DecidableEq Z] :
    Fintype.card (Dist Z) = Fintype.card Z * (Fintype.card Z - 1) := by
  let e : Dist Z ≃ (Σ x : Z, {y : Z // ¬ y = x}) :=
    ⟨fun p => ⟨p.val.1, p.val.2, Ne.symm p.property⟩,
     fun p => ⟨(p.1,p.2.val),Ne.symm p.2.property⟩,fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [Fintype.card_subtype_compl]

lemma count_bad :
    Fintype.card (BadPair B S) = B*S*(B*S-S+1) := by
  simp only [BadPair,Fintype.card_sum,Grid,Fintype.card_prod,count_dist,Fintype.card_fin]
  rw [show B*S-S=(B-1)*S by rw [Nat.sub_mul,one_mul]]
  ring

lemma var_count (hk : k = B*S-1) :
    Fintype.card (Phys A G B S k) = countM (Fintype.card (Node A G)) (B*S) := by
  simp only [Phys,Fintype.card_sum,Fintype.card_prod,Flag,count_dist,Grid,
    Fintype.card_fin,Fintype.card_bool,hk,countM]
  ring

lemma row_count [Fintype E] (hk : k = B*S-1) :
    Fintype.card (Index A G E B S k) =
      countP (Fintype.card (Node A G)) (Fintype.card (A ⊕ G)) (Fintype.card G)
        (Fintype.card E) B S (B*S) := by
  simp only [Index,Fintype.card_sum,Fintype.card_prod,Flag,count_dist,count_pick,
    Grid,Fintype.card_fin,Fintype.card_bool,hk,countP]
  rw [show Nat.choose 3 2 = 3 by decide,show B*S-S=(B-1)*S by rw [Nat.sub_mul,one_mul]]
  ring

end MultiOrder.Lift
end
end
