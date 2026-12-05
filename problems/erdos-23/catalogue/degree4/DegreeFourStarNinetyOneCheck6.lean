import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B12 : AdjMatrix 9 := paddedMatrix 9 28482061658595736814110
private def tag12 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 2, 3]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad12 : checkPaddedMatrix 9 1644707915 28482061658595736814110 = true := by decide +kernel
private theorem tagOK12 : checkTags B12 models tag12 = true := by decide +kernel
private theorem deg12 : degree B12 0 = 4 := by decide +kernel
private theorem score12 : evalTaggedGroups groups B12 tag12 = -336853525091687951101344 := by decide +kernel

theorem checked12 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 12))) < 0 := by
  change evalPreparedRows rows (matrix 9 1644707915) < 0
  have eq : B12 = matrix 9 1644707915 := paddedMatrix_eq pad12
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B12 tag12 deg12 modelsChecked tagOK12, score12]
  decide +kernel

private def B13 : AdjMatrix 9 := paddedMatrix 9 28500508402669446431262
private def tag13 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36066, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 4, 7, 1, 6, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad13 : checkPaddedMatrix 9 1648902219 28500508402669446431262 = true := by decide +kernel
private theorem tagOK13 : checkTags B13 models tag13 = true := by decide +kernel
private theorem deg13 : degree B13 0 = 4 := by decide +kernel
private theorem score13 : evalTaggedGroups groups B13 tag13 = -336850166304039517687152 := by decide +kernel

theorem checked13 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 13))) < 0 := by
  change evalPreparedRows rows (matrix 9 1648902219) < 0
  have eq : B13 = matrix 9 1648902219 := paddedMatrix_eq pad13
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B13 tag13 deg13 modelsChecked tagOK13, score13]
  decide +kernel

end DegreeFourStarNinetyOne
