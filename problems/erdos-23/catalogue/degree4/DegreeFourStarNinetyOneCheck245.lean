import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B490 : AdjMatrix 9 := paddedMatrix 9 965894902472363594859038
private def tag490 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 1, 4, 6, 7, 2, 3]), (101740, [0, 8, 6, 1, 4, 2, 3]), (101740, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad490 : checkPaddedMatrix 9 54799173707 965894902472363594859038 = true := by decide +kernel
private theorem tagOK490 : checkTags B490 models tag490 = true := by decide +kernel
private theorem deg490 : degree B490 0 = 4 := by decide +kernel
private theorem score490 : evalTaggedGroups groups B490 tag490 = -13948239151455013063866384 := by decide +kernel

theorem checked490 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 490))) < 0 := by
  change evalPreparedRows rows (matrix 9 54799173707) < 0
  have eq : B490 = matrix 9 54799173707 := paddedMatrix_eq pad490
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B490 tag490 deg490 modelsChecked tagOK490, score490]
  decide +kernel

private def B491 : AdjMatrix 9 := paddedMatrix 9 984691882981055543902750
private def tag491 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33955, [0, 2, 4, 5, 6, 1, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (33877, [0, 4, 5, 8, 1, 2, 3]), (33955, [0, 2, 3, 7, 6, 1, 4]), (34028, [0, 8, 6, 2, 4, 1, 3]), (34028, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad491 : checkPaddedMatrix 9 55851499595 984691882981055543902750 = true := by decide +kernel
private theorem tagOK491 : checkTags B491 models tag491 = true := by decide +kernel
private theorem deg491 : degree B491 0 = 4 := by decide +kernel
private theorem score491 : evalTaggedGroups groups B491 tag491 = -336856981575087378462528 := by decide +kernel

theorem checked491 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 491))) < 0 := by
  change evalPreparedRows rows (matrix 9 55851499595) < 0
  have eq : B491 = matrix 9 55851499595 := paddedMatrix_eq pad491
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B491 tag491 deg491 modelsChecked tagOK491, score491]
  decide +kernel

end DegreeFourStarNinetyOne
