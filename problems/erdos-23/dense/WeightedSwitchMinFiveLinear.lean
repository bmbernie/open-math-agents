import WeightedSwitchProfiles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Integer inequalities for degree-five through degree-eight switch profiles. -/

namespace Erdos23SwitchSat.MinFive

open Finset

structure LinearRow where
  coefficients : Fin 14 → ℤ
  bound : ℤ

def LinearRow.eval (row : LinearRow) (x : Fin 14 → ℤ) : ℤ :=
  ∑ i, row.coefficients i*x i

def LinearRow.holds (row : LinearRow) (x : Fin 14 → ℤ) : Prop := row.eval x ≤ row.bound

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
    (List.finRange 14).all fun j => decide (0 ≤ combined.coefficients j)

private theorem combination_holds (rows : List LinearRow) (weights : List ℕ) (x : Fin 14 → ℤ)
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
    (hc : checkCombination rows weights = true) (x : Fin 14 → ℤ)
    (positive : ∀ i, 0 ≤ x i) (hold : ∀ r ∈ rows, r.holds x) : False := by
  let combined := combination rows weights
  change (decide (combined.bound < 0) &&
    (List.finRange 14).all (fun i => decide (0 ≤ combined.coefficients i))) = true at hc
  simp only [Bool.and_eq_true] at hc
  have negative : combined.bound < 0 := of_decide_eq_true hc.1
  have nonnegative (i : Fin 14) : 0 ≤ combined.coefficients i :=
    of_decide_eq_true (List.all_eq_true.mp hc.2 i (List.mem_finRange i))
  have good : 0 ≤ combined.eval x :=
    sum_nonneg fun i _ => mul_nonneg (nonnegative i) (positive i)
  have upper : combined.eval x ≤ combined.bound := combination_holds rows weights x hold
  omega

structure DegreeCounts where
  five : ℕ
  six : ℕ
  seven : ℕ
  eight : ℕ
deriving DecidableEq

def DegreeCounts.total (c : DegreeCounts) : ℕ := c.five+c.six+c.seven+c.eight
def DegreeCounts.mass (c : DegreeCounts) : ℕ := 5*c.five+6*c.six+7*c.seven+8*c.eight

structure Mode where
  mass : ℕ
  core : DegreeCounts
deriving DecidableEq

def profilePoint (d x : ℕ) (i : Fin 14) : ℤ :=
  if i.val < 10 then
    if (d,x) = ([(5,1),(5,2),(6,1),(6,2),(7,1),(7,2),(7,3),(8,1),(8,2),(8,3)] : List (ℕ × ℕ))[i.val]! then
      1 else 0
  else if d = i.val-5 ∧ (if d ≤ 6 then 3 else 4) < x then 1 else 0

def capacityCoefficients : List (List ℤ) :=
  [[1,1,0,0,0,0,0,0,0,0,1,0,0,0],
   [0,0,1,1,0,0,0,0,0,0,0,1,0,0],
   [0,0,0,0,1,1,1,0,0,0,0,0,1,0],
   [0,0,0,0,0,0,0,1,1,1,0,0,0,1]]

def crossingLowerCoefficients : List ℤ := [-2,-1,-2,-1,-3,-2,-1,-3,-2,-1,1,1,1,1]
def crossingUpperCoefficients : List ℤ := [7,6,7,6,7,6,5,7,6,5,0,0,0,0]
def mixedCoefficients : List ℤ := [2,3,0,2,3,6,5,0,4,4,-3,-6,-4,-8]

def capacityRow (i : Fin 4) (bound : ℤ) : LinearRow := .literal capacityCoefficients[i.val]! bound
def crossingLowerRow (bound : ℤ) : LinearRow := .literal crossingLowerCoefficients bound
def crossingUpperRow (bound : ℤ) : LinearRow := .literal crossingUpperCoefficients bound
def mixedRow (bound : ℤ) : LinearRow := .literal mixedCoefficients bound

def gainBySlot : List ℕ := [3,1,4,2,5,3,1,6,4,2,0,0,0,0]

def countRow (t cap : ℕ) : LinearRow :=
  ⟨fun i => if t ≤ gainBySlot[i.val]! then 1 else 0,cap⟩

def crossingBase (d : ℕ) : ℤ := if d ≤ 6 then 3 else 4

def mixedBase (d : ℕ) : ℤ := [3,6,4,8][d-5]!

def classifyGain (d x t : ℕ) : ℤ := if 2*x < d ∧ t ≤ d-2*x then 1 else 0

set_option maxRecDepth 2500 in
set_option maxHeartbeats 0 in
theorem local_rows :
    ∀ (d x : Fin 9), 5 ≤ d.val ∧ 1 ≤ x.val →
      let p := profilePoint d.val x.val
      (∀ i : Fin 4, (capacityRow i 0).eval p ≤ if d.val = i.val+5 then 1 else 0) ∧
      (crossingLowerRow 0).eval p+crossingBase d.val ≤ x.val ∧
      (crossingUpperRow 0).eval p+x.val ≤ 8 ∧
      (mixedRow 0).eval p+mixedBase d.val = (x.val*(d.val+2-2*x.val) : ℕ) ∧
      ∀ t : Fin 11, 1 ≤ t.val → (countRow t.val 0).eval p = classifyGain d.val x.val t.val := by
  decide +kernel

def baseRows (mode : Mode) : List LinearRow :=
  let a : ℤ := mode.core.five
  let b : ℤ := mode.core.six
  let c : ℤ := mode.core.seven
  let d : ℤ := mode.core.eight
  let H : ℤ := mode.mass
  [capacityRow 0 a,capacityRow 1 b,capacityRow 2 c,capacityRow 3 d,
   crossingLowerRow (H-8-(3*a+3*b+4*c+4*d)),
   crossingUpperRow (8*(a+b+c+d)-(H-8)),
   mixedRow (520-7*H-(3*a+6*b+4*c+8*d)),
   countRow (66-mode.mass) 0]

theorem eval_sum {α : Type} (row : LinearRow) (R : Finset α) (p : α → Fin 14 → ℤ) :
    row.eval (fun i => ∑ a ∈ R, p a i) = ∑ a ∈ R, row.eval (p a) := by
  simp only [LinearRow.eval,mul_sum]
  exact sum_comm

end Erdos23SwitchSat.MinFive
