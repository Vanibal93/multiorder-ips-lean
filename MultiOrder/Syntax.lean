module
public import MultiOrder.Bridge

@[expose] public section
noncomputable section
open Finset SemanticD4Core SemanticD4Core.D4
open scoped Classical
namespace MultiOrder.Lift

/-- A literal carries its variable and the truth value which satisfies it.
A clause is a list, so even repeated physical rows have independent indices. -/
abbrev Lit (Z : Type) := Z × Bool
abbrev Row (Z : Type) := List (Lit Z)
abbrev Bin (Z : Type) := Lit Z × Lit Z
variable {Z : Type} {k : ℕ}

def test (x : Z → Prop) (l : Lit Z) : Prop :=
  if l.2 then x l.1 else ¬ x l.1
def hits (x : Z → Prop) (c : Row Z) : Prop := ∃ l ∈ c, test x l
def hit2 (x : Z → Prop) (d : Bin Z) : Prop := test x d.1 ∨ test x d.2
def neg (l : Lit Z) : Lit Z := (l.1,!l.2)
@[simp] lemma pos_test (x : Z → Prop) (z : Z) : test x (z,true) ↔ x z := by simp [test]
@[simp] lemma neg_test (x : Z → Prop) (z : Z) : test x (z,false) ↔ ¬ x z := by simp [test]
@[simp] lemma test_neg (x : Z → Prop) (l : Lit Z) : test x (neg l) ↔ ¬ test x l := by
  cases l with | mk z b => cases b <;> simp [neg]
@[simp] lemma hits_nil (x : Z → Prop) : ¬hits x [] := by simp [hits]
@[simp] lemma hits_cons (x : Z → Prop) (l : Lit Z) (c : Row Z) :
    hits x (l :: c) ↔ test x l ∨ hits x c := by simp [hits,or_and_right,exists_or]

def ind (p : Prop) : K := if p then 1 else 0
@[simp] lemma ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind,h]
@[simp] lemma ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind,h]

def polyLit {M : ℕ} (l : Lit (Fin M)) : Poly M :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1
def clausePoly {M : ℕ} (c : Row (Fin M)) : Poly M := (c.map polyLit).prod
def Width3 {M P : ℕ} (f : Fin P → Row (Fin M)) : Prop := ∀ i, (f i).length ≤ 3
def Refuted {M P : ℕ} (f : Fin P → Row (Fin M)) : Prop :=
  ¬ ∃ x : Fin M → Prop, ∀ i, hits x (f i)

lemma eval_lit {M : ℕ} (x : Fin M → Prop) (l : Lit (Fin M)) :
    MvPolynomial.eval (fun j => ind (x j)) (polyLit l) = ind (¬test x l) := by
  obtain ⟨i,b⟩ := l
  cases b <;> by_cases h : x i <;> simp [polyLit,ind,h]; decide

lemma eval_clause {M : ℕ} (x : Fin M → Prop) (c : Row (Fin M)) :
    MvPolynomial.eval (fun j => ind (x j)) (clausePoly c) = ind (¬hits x c) := by
  induction c with
  | nil => simp [clausePoly,ind]
  | cons l c ih =>
    rw [show clausePoly (l::c) = polyLit l * clausePoly c by simp [clausePoly],
      map_mul,eval_lit,ih,hits_cons]
    by_cases h : test x l <;> by_cases h' : hits x c <;> simp [ind,h,h']

lemma bool_zero {M : ℕ} (x : Fin M → K) (j : Fin M) :
    MvPolynomial.eval x (boolAx j) = 0 := by
  rw [boolAx,map_sub,map_pow,MvPolynomial.eval_X]
  exact (by decide : ∀ a : K, a^2-a = 0) _

/-- Running disjunctions with the first input aliased. -/
def prev (y : Fin (k+1) → Prop) (z : Fin k → Prop) (j : Fin k) : Prop :=
  if h : j.val = 0 then y 0 else z ⟨j.val-1,by omega⟩
def runOr (y : Fin (k+1) → Prop) (j : Fin k) : Prop :=
  ∃ i, i.val ≤ j.val+1 ∧ y (i : Fin (k+1))
def lastOr (y : Fin (k+1) → Prop) (z : Fin k → Prop) : Prop :=
  if h : 0 < k then z ⟨k-1,by omega⟩ else y 0

lemma prev_run (y : Fin (k+1) → Prop) (j : Fin k) :
    prev y (runOr y) j ↔ ∃ i : Fin (k+1), i.val ≤ j.val ∧ y i := by
  unfold prev
  split
  · rename_i hj
    constructor
    · exact fun h => ⟨0,by simp,h⟩
    · rintro ⟨i,hi,h⟩
      have : i = 0 := Fin.ext (by change i.val = 0; omega)
      exact this ▸ h
  · simp only [runOr, Nat.sub_add_cancel (show 1 ≤ j.val by omega)]

lemma run_rule (y : Fin (k+1) → Prop) (j : Fin k) :
    runOr y j ↔ prev y (runOr y) j ∨ y j.succ := by
  rw [prev_run]
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases e : i.val ≤ j.val
    · exact .inl ⟨i,e,h⟩
    · have eq : i = j.succ := Fin.ext (by simp; omega)
      exact .inr (eq ▸ h)
  · rintro (⟨i,hi,h⟩|h)
    · exact ⟨i,by omega,h⟩
    · exact ⟨j.succ,by simp,h⟩

lemma run_unique (y : Fin (k+1) → Prop) (z : Fin k → Prop)
    (hz : ∀ j, z j ↔ prev y z j ∨ y j.succ) : z = runOr y := by
  funext j
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    induction j using Fin.induction with
    | zero =>
      apply propext
      rw [hz,run_rule]
      simp [prev]
    | succ i ih =>
      apply propext
      rw [hz,run_rule]
      have e : prev y z i.succ = prev y (runOr y) i.succ := by
        simp only [prev,Fin.val_succ,Nat.succ_ne_zero, ↓reduceDIte,Nat.add_sub_cancel]
        exact ih
      rw [e]

lemma last_run (y : Fin (k+1) → Prop) : lastOr y (runOr y) ↔ ∃ i, y i := by
  unfold lastOr
  split
  · refine exists_congr fun i => and_iff_right ?_
    simp only
    omega
  · constructor
    · exact fun h => ⟨_,h⟩
    · rintro ⟨i,h⟩
      have e : i = 0 := Fin.ext (by change i.val = 0; omega)
      exact e ▸ h

end MultiOrder.Lift
end
end
