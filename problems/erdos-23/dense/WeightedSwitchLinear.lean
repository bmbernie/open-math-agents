import WeightedSwitchProfiles
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Exact nonnegative combinations for the profile-count inequalities. -/

namespace Erdos23SwitchSat

open Finset

structure LinearRow where
  coefficients : Fin 11 → ℤ
  bound : ℤ

def LinearRow.eval (row : LinearRow) (x : Fin 11 → ℤ) : ℤ :=
  ∑ i, row.coefficients i*x i

def LinearRow.holds (row : LinearRow) (x : Fin 11 → ℤ) : Prop := row.eval x ≤ row.bound

def LinearRow.literal (c : List ℤ) (bound : ℤ) : LinearRow :=
  ⟨fun i => c[i.val]!,bound⟩

theorem eval_eleven (row : LinearRow) (x : Fin 11 → ℤ) :
    row.eval x =
      row.coefficients 0*x 0+(row.coefficients 1*x 1+(row.coefficients 2*x 2+
      (row.coefficients 3*x 3+(row.coefficients 4*x 4+(row.coefficients 5*x 5+
      (row.coefficients 6*x 6+(row.coefficients 7*x 7+(row.coefficients 8*x 8+
      (row.coefficients 9*x 9+row.coefficients 10*x 10))))))))) := by
  simp only [LinearRow.eval,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

private def dot : List ℤ → List ℤ → ℤ
  | c::cs, x::xs => c*x+dot cs xs
  | _, _ => 0

private def samples (x : Fin 11 → ℤ) : List ℤ :=
  [x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10]

private theorem literal_eval (x : Fin 11 → ℤ) (b c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℤ) :
    (LinearRow.literal [c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,c₁₀] b).eval x =
      dot [c₀,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉,c₁₀] (samples x) := by
  rw [eval_eleven]
  simp only [samples,dot,add_zero]
  rfl

private def combination : List LinearRow → List ℕ → LinearRow
  | a::as, m::ms =>
    let rest := combination as ms
    ⟨fun j => (m : ℤ)*a.coefficients j+rest.coefficients j,(m : ℤ)*a.bound+rest.bound⟩
  | _, _ => ⟨fun _ => 0,0⟩

def checkCombination (rows : List LinearRow) (multipliers : List ℕ) : Bool :=
  let combined := combination rows multipliers
  decide (combined.bound < 0) &&
    (List.finRange 11).all fun j => decide (0 ≤ combined.coefficients j)

private theorem combination_holds (rows : List LinearRow) (weights : List ℕ) (x : Fin 11 → ℤ)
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
    (hc : checkCombination rows weights = true) (x : Fin 11 → ℤ)
    (positive : ∀ i, 0 ≤ x i) (hold : ∀ r ∈ rows, r.holds x) : False := by
  let combined := combination rows weights
  change (decide (combined.bound < 0) &&
    (List.finRange 11).all (fun i => decide (0 ≤ combined.coefficients i))) = true at hc
  simp only [Bool.and_eq_true] at hc
  have negative : combined.bound < 0 := of_decide_eq_true hc.1
  have nonnegative (i : Fin 11) : 0 ≤ combined.coefficients i :=
    of_decide_eq_true (List.all_eq_true.mp hc.2 i (List.mem_finRange i))
  have good : 0 ≤ combined.eval x :=
    sum_nonneg fun i _ => mul_nonneg (nonnegative i) (positive i)
  have upper : combined.eval x ≤ combined.bound := combination_holds rows weights x hold
  omega

def baseLinearRows (mode : SwitchMode) : List LinearRow :=
  let H : ℤ := mode.mass
  let a : ℤ := mode.core.six
  let b : ℤ := mode.core.seven
  let c : ℤ := mode.core.eight
  [LinearRow.literal [1,1,0,0,0,0,0,0,1,0,0] a,
    LinearRow.literal [0,0,1,1,1,0,0,0,0,1,0] b,
    LinearRow.literal [0,0,0,0,0,1,1,1,0,0,1] c,
    LinearRow.literal [-2,-1,-3,-2,-1,-3,-2,-1,1,1,1] (H-8-(3*a+4*b+4*c)),
    LinearRow.literal [7,6,7,6,5,7,6,5,0,0,0] (8*(a+b+c)-(H-8)),
    LinearRow.literal [0,2,3,6,5,0,4,4,-6,-4,-8] (520-7*H-(6*a+4*b+8*c))]

def gainBySlot : List ℕ := [4,2,5,3,1,6,4,2,0,0,0]

def countRow (t cap : ℕ) : LinearRow :=
  ⟨fun i => if t ≤ gainBySlot[i.val]! then 1 else 0,cap⟩

def roomCredit (room : ℕ) (left : CoreCounts) : CoreCounts :=
  let eight := min room left.eight
  let six := min (room-eight) left.six
  let seven := min (room-eight-six) left.seven
  ⟨six,seven,eight⟩

private theorem min_add_min_sub (a b c : ℕ) : min a b+min (a-min a b) c = min a (b+c) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h,min_eq_left (by omega : a ≤ b+c),Nat.sub_self,zero_min,add_zero]
  · rw [min_eq_right (by omega : b ≤ a)]
    by_cases hi : a-b ≤ c
    · rw [min_eq_left hi,min_eq_left (by omega : a ≤ b+c)]
      omega
    · rw [min_eq_right (by omega : c ≤ a-b),min_eq_right (by omega : b+c ≤ a)]

theorem roomCredit_bounds (room : ℕ) (left : CoreCounts) :
    let C := roomCredit room left
    C.six ≤ left.six ∧ C.seven ≤ left.seven ∧ C.eight ≤ left.eight ∧ C.six+C.seven+C.eight ≤ room := by
  dsimp [roomCredit]
  have a : min room left.eight ≤ room := min_le_left ..
  have b : min (room-min room left.eight) left.six ≤ room-min room left.eight := min_le_left ..
  have c : min (room-min room left.eight-min (room-min room left.eight) left.six) left.seven ≤
      room-min room left.eight-min (room-min room left.eight) left.six := min_le_left ..
  exact ⟨min_le_right ..,min_le_right ..,min_le_right ..,by omega⟩

theorem roomCredit_value (room : ℕ) (left : CoreCounts) :
    let C := roomCredit room left
    6*C.six+4*C.seven+8*C.eight =
      2*min room left.eight+2*min room (left.eight+left.six)+4*min room (left.eight+left.six+left.seven) := by
  let C := roomCredit room left
  change 6*C.six+4*C.seven+8*C.eight = _
  have e : C.eight = min room left.eight := rfl
  have es : C.eight+C.six = min room (left.eight+left.six) :=
    min_add_min_sub room left.eight left.six
  have esa : C.eight+C.six+C.seven = min room (left.eight+left.six+left.seven) := by
    have eq : C.seven = min (room-(C.eight+C.six)) left.seven := by
      change min (room-C.eight-C.six) left.seven = _
      rw [Nat.sub_sub]
    rw [eq,es]
    exact min_add_min_sub room (left.eight+left.six) left.seven
  omega

def linearPoint (mode : SwitchMode) (p : SwitchProfiles) : Fin 11 → ℤ :=
  let r := roomCredit (mode.mass-8-p.minCross mode.core) (p.left mode.core)
  fun i => Int.ofNat ([p.six.ones,p.six.twos,p.seven.ones,p.seven.twos,p.seven.threes,
    p.eight.ones,p.eight.twos,p.eight.threes,r.six,r.seven,r.eight][i.val]!)

theorem linearPoint_nonneg (mode : SwitchMode) (p : SwitchProfiles) (i : Fin 11) :
    0 ≤ linearPoint mode p i := Int.natCast_nonneg _

private def columns (p : SwitchProfiles) (credit : CoreCounts) (i : Fin 11) : ℤ :=
  Int.ofNat ([p.six.ones,p.six.twos,p.seven.ones,p.seven.twos,p.seven.threes,
    p.eight.ones,p.eight.twos,p.eight.threes,credit.six,credit.seven,credit.eight][i.val]!)

private theorem samples_columns (p : SwitchProfiles) (C : CoreCounts) :
    samples (columns p C) =
      [↑p.six.ones,↑p.six.twos,↑p.seven.ones,↑p.seven.twos,↑p.seven.threes,
        ↑p.eight.ones,↑p.eight.twos,↑p.eight.threes,↑C.six,↑C.seven,↑C.eight] := rfl

set_option maxHeartbeats 120000 in
private theorem base_holds_of_bounds (mode : SwitchMode) (p : SwitchProfiles) (B C : CoreCounts)
    (zero : p.six.threes = 0) (Hlo : 8 ≤ mode.mass) (Hhi : mode.mass ≤ 59)
    (e6 : B.six+p.six.total = mode.core.six)
    (e7 : B.seven+p.seven.total = mode.core.seven)
    (e8 : B.eight+p.eight.total = mode.core.eight)
    (r6 : C.six ≤ B.six) (r7 : C.seven ≤ B.seven) (r8 : C.eight ≤ B.eight)
    (tLow : p.cross+3*B.six+4*B.seven+4*B.eight+C.six+C.seven+C.eight ≤ mode.mass-8)
    (tHigh : mode.mass-8 ≤ p.cross+8*(B.six+B.seven+B.eight))
    (mix : p.mixed+6*B.six+4*B.seven+8*B.eight ≤
      520-7*mode.mass+6*C.six+4*C.seven+8*C.eight) :
    ∀ row ∈ baseLinearRows mode, row.holds (columns p C) := by
  simp only [PositiveCounts.total,zero,Nat.add_zero] at e6 e7 e8
  simp only [SwitchProfiles.cross,PositiveCounts.cross,zero,Nat.mul_zero,Nat.add_zero] at tLow tHigh
  simp only [SwitchProfiles.mixed,PositiveCounts.mixed,zero,Nat.mul_zero,Nat.add_zero] at mix
  have lim : 7*mode.mass ≤ 520 := by omega
  intro row hr
  simp only [baseLinearRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [LinearRow.holds,literal_eval,samples_columns] <;>
    simp only [LinearRow.literal,dot,one_mul,zero_mul,zero_add,add_zero]
  · clear e7 e8 r7 r8 tLow tHigh mix
    omega
  · clear e6 e8 r6 r8 tLow tHigh mix
    omega
  · clear e6 e7 r6 r7 tLow tHigh mix
    omega
  · clear r6 r7 r8 tHigh mix
    omega
  · clear r6 r7 r8 tLow mix
    omega
  · clear r6 r7 r8 tLow tHigh
    omega

set_option maxHeartbeats 650000 in
theorem baseLinearRows_hold (mode : SwitchMode) (p : SwitchProfiles)
    (c6 : p.six.total ≤ mode.core.six) (c7 : p.seven.total ≤ mode.core.seven)
    (c8 : p.eight.total ≤ mode.core.eight) (zero : p.six.threes = 0)
    (Hlo : 8 ≤ mode.mass) (Hhi : mode.mass ≤ 59)
    (fit : p.fits mode.core mode.mass) :
    ∀ row ∈ baseLinearRows mode, row.holds (linearPoint mode p) := by
  let B := p.left mode.core
  let room := mode.mass-8-p.minCross mode.core
  let C := roomCredit room B
  have e6 : B.six+p.six.total = mode.core.six := Nat.sub_add_cancel c6
  have e7 : B.seven+p.seven.total = mode.core.seven := Nat.sub_add_cancel c7
  have e8 : B.eight+p.eight.total = mode.core.eight := Nat.sub_add_cancel c8
  obtain ⟨r6,r7,r8,rt⟩ := roomCredit_bounds room B
  have saving := roomCredit_value room B
  change 6*C.six+4*C.seven+8*C.eight = p.maxCredit mode.core mode.mass at saving
  have tLow : p.cross+3*B.six+4*B.seven+4*B.eight+C.six+C.seven+C.eight ≤ mode.mass-8 := by
    have h := fit.1
    change p.cross+3*B.six+4*B.seven+4*B.eight ≤ mode.mass-8 at h
    change C.six+C.seven+C.eight ≤ mode.mass-8-(p.cross+3*B.six+4*B.seven+4*B.eight) at rt
    omega
  have tHigh : mode.mass-8 ≤ p.cross+8*(B.six+B.seven+B.eight) := fit.2.1
  have mix : p.mixed+6*B.six+4*B.seven+8*B.eight ≤ 520-7*mode.mass+6*C.six+4*C.seven+8*C.eight := by
    have h := fit.2.2.1
    change p.mixed+6*B.six+4*B.seven+8*B.eight ≤
      520-7*mode.mass+p.maxCredit mode.core mode.mass at h
    omega
  exact base_holds_of_bounds mode p B C zero Hlo Hhi e6 e7 e8 r6 r7 r8 tLow tHigh mix

def baseLinearRowsWithBudget (mixedBound : ℕ) (mode : SwitchMode) : List LinearRow :=
  let H : ℤ := mode.mass
  let a : ℤ := mode.core.six
  let b : ℤ := mode.core.seven
  let c : ℤ := mode.core.eight
  [LinearRow.literal [1,1,0,0,0,0,0,0,1,0,0] a,
    LinearRow.literal [0,0,1,1,1,0,0,0,0,1,0] b,
    LinearRow.literal [0,0,0,0,0,1,1,1,0,0,1] c,
    LinearRow.literal [-2,-1,-3,-2,-1,-3,-2,-1,1,1,1] (H-8-(3*a+4*b+4*c)),
    LinearRow.literal [7,6,7,6,5,7,6,5,0,0,0] (8*(a+b+c)-(H-8)),
    LinearRow.literal [0,2,3,6,5,0,4,4,-6,-4,-8] ((mixedBound : ℤ)-(6*a+4*b+8*c))]

set_option maxHeartbeats 120000 in
private theorem base_budget_holds_of_bounds (mixedBound : ℕ) (mode : SwitchMode) (p : SwitchProfiles) (B C : CoreCounts)
    (zero : p.six.threes = 0) (Hlo : 8 ≤ mode.mass)
    (e6 : B.six+p.six.total = mode.core.six)
    (e7 : B.seven+p.seven.total = mode.core.seven)
    (e8 : B.eight+p.eight.total = mode.core.eight)
    (r6 : C.six ≤ B.six) (r7 : C.seven ≤ B.seven) (r8 : C.eight ≤ B.eight)
    (tLow : p.cross+3*B.six+4*B.seven+4*B.eight+C.six+C.seven+C.eight ≤ mode.mass-8)
    (tHigh : mode.mass-8 ≤ p.cross+8*(B.six+B.seven+B.eight))
    (mix : p.mixed+6*B.six+4*B.seven+8*B.eight ≤
      mixedBound+6*C.six+4*C.seven+8*C.eight) :
    ∀ row ∈ baseLinearRowsWithBudget mixedBound mode, row.holds (columns p C) := by
  simp only [PositiveCounts.total,zero,Nat.add_zero] at e6 e7 e8
  simp only [SwitchProfiles.cross,PositiveCounts.cross,zero,Nat.mul_zero,Nat.add_zero] at tLow tHigh
  simp only [SwitchProfiles.mixed,PositiveCounts.mixed,zero,Nat.mul_zero,Nat.add_zero] at mix
  intro row hr
  simp only [baseLinearRowsWithBudget,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [LinearRow.holds,literal_eval,samples_columns] <;>
    simp only [LinearRow.literal,dot,one_mul,zero_mul,zero_add,add_zero]
  · clear e7 e8 r7 r8 tLow tHigh mix
    omega
  · clear e6 e8 r6 r8 tLow tHigh mix
    omega
  · clear e6 e7 r6 r7 tLow tHigh mix
    omega
  · clear r6 r7 r8 tHigh mix
    omega
  · clear r6 r7 r8 tLow mix
    omega
  · clear r6 r7 r8 tLow tHigh
    omega

set_option maxHeartbeats 650000 in
theorem baseLinearRowsWithBudget_hold (mixedBound excludedGain : ℕ) (mode : SwitchMode) (p : SwitchProfiles)
    (c6 : p.six.total ≤ mode.core.six) (c7 : p.seven.total ≤ mode.core.seven)
    (c8 : p.eight.total ≤ mode.core.eight) (zero : p.six.threes = 0)
    (Hlo : 8 ≤ mode.mass)
    (fit : p.fitsWithBudget mode.core mode.mass mixedBound excludedGain) :
    ∀ row ∈ baseLinearRowsWithBudget mixedBound mode, row.holds (linearPoint mode p) := by
  let B := p.left mode.core
  let room := mode.mass-8-p.minCross mode.core
  let C := roomCredit room B
  have e6 : B.six+p.six.total = mode.core.six := Nat.sub_add_cancel c6
  have e7 : B.seven+p.seven.total = mode.core.seven := Nat.sub_add_cancel c7
  have e8 : B.eight+p.eight.total = mode.core.eight := Nat.sub_add_cancel c8
  obtain ⟨r6,r7,r8,rt⟩ := roomCredit_bounds room B
  have saving := roomCredit_value room B
  change 6*C.six+4*C.seven+8*C.eight = p.maxCredit mode.core mode.mass at saving
  have tLow : p.cross+3*B.six+4*B.seven+4*B.eight+C.six+C.seven+C.eight ≤ mode.mass-8 := by
    have h := fit.1
    change p.cross+3*B.six+4*B.seven+4*B.eight ≤ mode.mass-8 at h
    change C.six+C.seven+C.eight ≤ mode.mass-8-(p.cross+3*B.six+4*B.seven+4*B.eight) at rt
    omega
  have tHigh : mode.mass-8 ≤ p.cross+8*(B.six+B.seven+B.eight) := fit.2.1
  have mix : p.mixed+6*B.six+4*B.seven+8*B.eight ≤ mixedBound+6*C.six+4*C.seven+8*C.eight := by
    have h := fit.2.2.1
    change p.mixed+6*B.six+4*B.seven+8*B.eight ≤
      mixedBound+p.maxCredit mode.core mode.mass at h
    omega
  exact base_budget_holds_of_bounds mixedBound mode p B C zero Hlo e6 e7 e8 r6 r7 r8 tLow tHigh mix

theorem countRow_holds (mode : SwitchMode) (p : SwitchProfiles) (t cap : ℕ)
    (positive : 1 ≤ t) (small : t ≤ 6) (zero : p.six.threes = 0) (bound : p.capacity t ≤ cap) :
    (countRow t cap).holds (linearPoint mode p) := by
  have literal : countRow t cap =
      LinearRow.literal (gainBySlot.map fun g => if t ≤ g then 1 else 0) cap := by
    apply congrArg (fun coefficients => LinearRow.mk coefficients (cap : ℤ))
    funext i
    fin_cases i <;> rfl
  have eq : (countRow t cap).eval (linearPoint mode p) = (p.capacity t : ℤ) := by
    let C := roomCredit (mode.mass-8-p.minCross mode.core) (p.left mode.core)
    change (countRow t cap).eval (columns p C) = _
    rw [literal]
    interval_cases t <;>
      norm_num [gainBySlot,literal_eval,samples_columns,dot,SwitchProfiles.capacity,
        PositiveCounts.threshold,zero] <;> omega
  rw [LinearRow.holds,eq]
  change (p.capacity t : ℤ) ≤ (cap : ℤ)
  exact_mod_cast bound

end Erdos23SwitchSat

