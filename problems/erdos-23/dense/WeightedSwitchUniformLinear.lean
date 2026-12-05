import WeightedSwitchProfiles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Integer inequalities for the full degree-four to degree-nine profile range. -/

namespace Erdos23SwitchSat.Uniform

open Finset

structure LinearRow where
  coefficients : Fin 27 → ℤ
  bound : ℤ

def LinearRow.eval (row : LinearRow) (x : Fin 27 → ℤ) : ℤ :=
  ∑ i, row.coefficients i*x i

def LinearRow.holds (row : LinearRow) (x : Fin 27 → ℤ) : Prop := row.eval x ≤ row.bound

def LinearRow.literal (c : List ℤ) (bound : ℤ) : LinearRow :=
  ⟨fun i => c[i.val]!,bound⟩

private def combination : List LinearRow → List ℕ → LinearRow
  | a::as, m::ms =>
    let rest := combination as ms
    ⟨fun j => (m : ℤ)*a.coefficients j+rest.coefficients j,(m : ℤ)*a.bound+rest.bound⟩
  | _, _ => ⟨fun _ => 0,0⟩

def checkCombination (rows : List LinearRow) (multipliers : List ℕ) : Bool :=
  let combined := combination rows multipliers
  decide (combined.bound < 0) &&
    (List.finRange 27).all fun j => decide (0 ≤ combined.coefficients j)

private theorem combination_holds (rows : List LinearRow) (weights : List ℕ) (x : Fin 27 → ℤ)
    (hold : ∀ r ∈ rows, r.holds x) : (combination rows weights).holds x := by
  induction rows generalizing weights with
  | nil => cases weights <;> simp [combination,LinearRow.holds,LinearRow.eval]
  | cons head tail ih =>
    cases weights with
    | nil => simp [combination,LinearRow.holds,LinearRow.eval]
    | cons m ms =>
      have headGood : head.holds x := hold head (by simp)
      have tailGood : (combination tail ms).holds x := ih ms (fun a ha => hold a (by simp [ha]))
      have eq : (combination (head::tail) (m::ms)).eval x =
          (m : ℤ)*head.eval x+(combination tail ms).eval x := by
        simp only [LinearRow.eval,combination,add_mul,mul_assoc,sum_add_distrib,mul_sum]
      change (combination (head::tail) (m::ms)).eval x ≤
        (m : ℤ)*head.bound+(combination tail ms).bound
      rw [eq]
      exact add_le_add (mul_le_mul_of_nonneg_left headGood (Int.natCast_nonneg m)) tailGood

theorem combination_eliminates (rows : List LinearRow) (weights : List ℕ)
    (hc : checkCombination rows weights = true) (x : Fin 27 → ℤ)
    (positive : ∀ i, 0 ≤ x i) (hold : ∀ r ∈ rows, r.holds x) : False := by
  let combined := combination rows weights
  change (decide (combined.bound < 0) &&
    (List.finRange 27).all (fun i => decide (0 ≤ combined.coefficients i))) = true at hc
  simp only [Bool.and_eq_true] at hc
  have negative : combined.bound < 0 := of_decide_eq_true hc.1
  have nonnegative (i : Fin 27) : 0 ≤ combined.coefficients i :=
    of_decide_eq_true (List.all_eq_true.mp hc.2 i (List.mem_finRange i))
  have good : 0 ≤ combined.eval x :=
    sum_nonneg fun i _ => mul_nonneg (nonnegative i) (positive i)
  have upper : combined.eval x ≤ combined.bound := combination_holds rows weights x hold
  omega


structure Mode where
  edges : ℕ
  star : ℕ
  mass : ℕ
deriving DecidableEq

def profilePoint (d x : ℕ) (i : Fin 27) : ℤ :=
  if i.val < 15 then
    if (d,x) = ([(4,1),(5,1),(5,2),(6,1),(6,2),(7,1),(7,2),(7,3),(8,1),(8,2),(8,3),(9,1),(9,2),(9,3),(9,4)] : List (ℕ × ℕ))[i.val]! then 1 else 0
  else if i.val < 21 then
    if d = i.val-11 ∧ (d+1)/2 < x then 1 else 0
  else if d = i.val-17 then 1 else 0

def capacityCoefficients : List (List ℤ) := [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0],[0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,1,0,0,0,0,0,-1]]
def crossingLowerCoefficients : List ℤ := [-1,-2,-1,-2,-1,-3,-2,-1,-3,-2,-1,-4,-3,-2,-1,1,1,1,1,1,1,2,3,3,4,4,5]
def crossingUpperCoefficients : List ℤ := [8,8,7,8,7,8,7,6,8,7,6,8,7,6,5,0,0,0,0,0,0,-9,-9,-9,-9,-9,-9]
def mixedCoefficients : List ℤ := [0,2,3,0,2,3,6,5,0,4,4,4,9,10,7,-4,-3,-6,-4,-8,-5,4,3,6,4,8,5]
def cardUpperCoefficients : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1]
def cardLowerCoefficients : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,-1,-1,-1]
def degreeUpperCoefficients : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,6,7,8,9]
def degreeLowerCoefficients : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4,-5,-6,-7,-8,-9]
def gradeCoefficients : List (List ℤ) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]]

def capacityRow (i : Fin 6) : LinearRow := .literal capacityCoefficients[i.val]! 0
def crossingLowerRow (bound : ℤ) : LinearRow := .literal crossingLowerCoefficients bound
def crossingUpperRow (bound : ℤ) : LinearRow := .literal crossingUpperCoefficients bound
def mixedRow (bound : ℤ) : LinearRow := .literal mixedCoefficients bound
def cardUpperRow (bound : ℤ) : LinearRow := .literal cardUpperCoefficients bound
def cardLowerRow (bound : ℤ) : LinearRow := .literal cardLowerCoefficients bound
def degreeUpperRow (bound : ℤ) : LinearRow := .literal degreeUpperCoefficients bound
def degreeLowerRow (bound : ℤ) : LinearRow := .literal degreeLowerCoefficients bound
def gradeRow (i : Fin 3) (bound : ℤ) : LinearRow := .literal gradeCoefficients[i.val]! bound

def gainBySlot : List ℕ := [2,3,1,4,2,5,3,1,6,4,2,7,5,3,1,0,0,0,0,0,0,0,0,0,0,0,0]

def countRow (t cap : ℕ) : LinearRow :=
  ⟨fun i => if t ≤ gainBySlot[i.val]! then 1 else 0,cap⟩

def classifyGain (d x t : ℕ) : ℤ := if 2*x < d ∧ t ≤ d-2*x then 1 else 0

def LocalRows (d x : ℕ) : Prop :=
    let p := profilePoint d x
    (∀ i : Fin 6, (capacityRow i).eval p ≤ 0) ∧
    (crossingLowerRow 0).eval p ≤ x ∧
    (crossingUpperRow 0).eval p+(x : ℤ) ≤ 0 ∧
    (mixedRow 0).eval p = (x*(d+2-2*x) : ℕ) ∧
    (cardUpperRow 0).eval p = 1 ∧
    (cardLowerRow 0).eval p = -1 ∧
    (degreeUpperRow 0).eval p = d ∧
    (degreeLowerRow 0).eval p = -(d : ℤ) ∧
    (∀ i : Fin 3, (gradeRow i 0).eval p*((5-i.val : ℕ) : ℤ)+(d : ℤ) ≤ 9) ∧
    ∀ t : Fin 11, 1 ≤ t.val → (countRow t.val 0).eval p = classifyGain d x t.val

instance (d x : ℕ) : Decidable (LocalRows d x) := by unfold LocalRows; infer_instance

set_option maxRecDepth 3500 in
set_option maxHeartbeats 0 in
theorem local_rows : ∀ (d x : Fin 10), 4 ≤ d.val ∧ 1 ≤ x.val → LocalRows d.val x.val := by
  decide +kernel

def baseRows (mode : Mode) : List LinearRow :=
  let M : ℤ := mode.edges
  let H : ℤ := mode.mass
  let D : ℤ := mode.star
  [capacityRow 0,capacityRow 1,capacityRow 2,capacityRow 3,capacityRow 4,capacityRow 5,
    crossingLowerRow (H-D),crossingUpperRow (D-H),
    mixedRow ((M-26)*D-(D-1)*H),countRow (mode.edges-25-mode.mass) 0,
    cardUpperRow (24-D),cardLowerRow (D-24),
    degreeUpperRow (2*M-D-H),degreeLowerRow (D+H-2*M),
    gradeRow 0 8,gradeRow 1 10,gradeRow 2 14]

theorem eval_sum {α : Type} (row : LinearRow) (R : Finset α) (p : α → Fin 27 → ℤ) :
    row.eval (fun i => ∑ a ∈ R, p a i) = ∑ a ∈ R, row.eval (p a) := by
  simp only [LinearRow.eval,mul_sum]
  exact sum_comm

end Erdos23SwitchSat.Uniform

