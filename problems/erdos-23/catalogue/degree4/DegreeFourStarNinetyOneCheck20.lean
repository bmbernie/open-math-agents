import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B40 : AdjMatrix 9 := paddedMatrix 9 56760811729287180042782
private def tag40 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33965, [0, 1, 6, 3, 5, 2, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 1, 3, 6, 7, 2, 4]), (36216, [0, 8, 6, 3, 1, 2, 4]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad40 : checkPaddedMatrix 9 3242526795 56760811729287180042782 = true := by decide +kernel
private theorem tagOK40 : checkTags B40 models tag40 = true := by decide +kernel
private theorem deg40 : degree B40 0 = 4 := by decide +kernel
private theorem score40 : evalTaggedGroups groups B40 tag40 = -336850644321010238124096 := by decide +kernel

theorem checked40 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 40))) < 0 := by
  change evalPreparedRows rows (matrix 9 3242526795) < 0
  have eq : B40 = matrix 9 3242526795 := paddedMatrix_eq pad40
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B40 tag40 deg40 modelsChecked tagOK40, score40]
  decide +kernel

private def B41 : AdjMatrix 9 := paddedMatrix 9 56760920314847925961246
private def tag41 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36066, [0, 7, 4, 6, 1, 3, 2]), (36066, [0, 8, 4, 6, 2, 3, 1]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad41 : checkPaddedMatrix 9 3242737739 56760920314847925961246 = true := by decide +kernel
private theorem tagOK41 : checkTags B41 models tag41 = true := by decide +kernel
private theorem deg41 : degree B41 0 = 4 := by decide +kernel
private theorem score41 : evalTaggedGroups groups B41 tag41 = -2631225519916276079935584 := by decide +kernel

theorem checked41 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 41))) < 0 := by
  change evalPreparedRows rows (matrix 9 3242737739) < 0
  have eq : B41 = matrix 9 3242737739 := paddedMatrix_eq pad41
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B41 tag41 deg41 modelsChecked tagOK41, score41]
  decide +kernel

end DegreeFourStarNinetyOne
