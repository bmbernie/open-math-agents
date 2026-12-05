import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B498 : AdjMatrix 9 := paddedMatrix 9 1088731744448691082494494
private def tag498 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33965, [0, 3, 7, 4, 5, 1, 2]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33965, [0, 4, 7, 3, 6, 1, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad498 : checkPaddedMatrix 9 61791019083 1088731744448691082494494 = true := by decide +kernel
private theorem tagOK498 : checkTags B498 models tag498 = true := by decide +kernel
private theorem deg498 : degree B498 0 = 4 := by decide +kernel
private theorem score498 : evalTaggedGroups groups B498 tag498 = -20899301486583781089403920 := by decide +kernel

theorem checked498 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 498))) < 0 := by
  change evalPreparedRows rows (matrix 9 61791019083) < 0
  have eq : B498 = matrix 9 61791019083 := paddedMatrix_eq pad498
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B498 tag498 deg498 modelsChecked tagOK498, score498]
  decide +kernel

private def B499 : AdjMatrix 9 := paddedMatrix 9 1088731744732360787493406
private def tag499 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 3, 5, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 4, 7, 3, 6, 1, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad499 : checkPaddedMatrix 9 61791027275 1088731744732360787493406 = true := by decide +kernel
private theorem tagOK499 : checkTags B499 models tag499 = true := by decide +kernel
private theorem deg499 : degree B499 0 = 4 := by decide +kernel
private theorem score499 : evalTaggedGroups groups B499 tag499 = -336872356602731235737136 := by decide +kernel

theorem checked499 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 499))) < 0 := by
  change evalPreparedRows rows (matrix 9 61791027275) < 0
  have eq : B499 = matrix 9 61791027275 := paddedMatrix_eq pad499
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B499 tag499 deg499 modelsChecked tagOK499, score499]
  decide +kernel

end DegreeFourStarNinetyOne
