import Erdos23Certificate101To102H8WidePrepared
import Erdos23Certificate101To102H8Group32
import FlagReplayCoreThreeProof
import PreparedGramRows

namespace Erdos23Certificate101To102H8Wide

open Erdos23Enumeration Erdos23RegularEight
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def unionRowsAt (root : Fin 8) : List (List ℕ) :=
  let ts := (Erd23Core.orderedTriples 8).filter (Erd23Core.tripleOutside root)
  ts.map fun x => ts.map (Erd23Core.tripleUnion x)

private theorem unionRows_correct (root : Fin 8) : unionRows = unionRowsAt root := by
  fin_cases root <;> decide +kernel

theorem zip_map_sum (f : α → β) (g : α → γ) (value : β → γ → ℤ) (xs : List α) :
    ((xs.map f).zipWith value (xs.map g)).sum = (xs.map fun x => value (f x) (g x)).sum := by
  simp [List.zipWith_map_left, List.zipWith_map_right]

private theorem rootPrepared_correct (A : AdjMatrix 8) (root : Fin 8) :
    rootPrepared rankedCoefficient factor (codeBank A root) =
      Erd23Core.threeRoot A root coeff factor := by
  unfold rootPrepared Erd23Core.threeRoot codeBank
  rw [unionRows_correct root]
  unfold unionRowsAt coeff
  rw [zip_map_sum]
  simp only [List.map_map]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  unfold rowPrepared
  rw [zip_map_sum]
  rfl

private theorem preparedScore_sem (A : AdjMatrix 8) :
    preparedScore A = Erd23Core.threeScore A coeff factor := by
  unfold preparedScore Erd23Core.threeScore
  exact congrArg List.sum (List.map_congr_left fun x _ => rootPrepared_correct A x)

private theorem factor_correct (u : ℕ) (lo : 3 ≤ u) (hi : u ≤ 6) :
    factor u = momentPairFactor 25 8 1 3 u := by
  have casesU : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
  rcases casesU with rfl | rfl | rfl | rfl <;> decide +kernel

open Erdos23Certificate101To102H8Group32 in
private def wideTable : SparseMomentTable where
  codes := codes
  values := memo
  outerSize := rfl
  innerSize := by
    change ∀ i : Fin 12, (memo[i.val]'i.isLt).size = 12
    decide +kernel

open Erdos23Certificate101To102H8Group32 in
private theorem wideTableCheck : checkPreparedTable wideTable vectors = true := by
  apply checkedPreparedGramRows
  intro i
  change preparedGramRowOK wideTable vectors (i : Fin 12).val = true
  fin_cases i <;> decide +kernel

open Erdos23Certificate101To102H8Group32 in
theorem coeff_correct (a b : Fin 64) :
    coeff a.val b.val = vectorIndexedCoefficient codes vectors Erdos23Certificate101To102H8Group32.ranks a b := by
  have checked : indexedCoefficient (d := 64) wideTable Erdos23Certificate101To102H8Group32.ranks =
      vectorIndexedCoefficient codes vectors Erdos23Certificate101To102H8Group32.ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq wideTable rows vectors
      vectorsCorrect covers wideTableCheck,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers Erdos23Certificate101To102H8Group32.ranks ranksCorrect]
  exact congrFun (congrFun checked a) b

theorem wideScore_eq (A : AdjMatrix 8) (symm : Symmetric A)
    (loopless : ∀ v, A v v = false) (roots : RootSource A 1 0) :
    preparedScore A = Erdos23Certificate101To102H8Group32.group.evaluate A roots := by
  rw [preparedScore_sem, threeScore_eq 25 A symm loopless roots (by decide) codeBound_three_one coeff
    factor factor_correct]
  unfold Erdos23Certificate101To102H8Group32.group EvaluatedRootGroup.vectorBlock
  congr 1
  funext a b
  exact coeff_correct a b

end Erdos23Certificate101To102H8Wide



