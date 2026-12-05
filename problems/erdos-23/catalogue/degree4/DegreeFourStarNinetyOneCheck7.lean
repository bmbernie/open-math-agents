import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B14 : AdjMatrix 9 := paddedMatrix 9 28703174381543553942046
private def tag14 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 1, 5, 6, 2, 3, 4]), (34028, [0, 7, 5, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad14 : checkPaddedMatrix 9 1694566475 28703174381543553942046 = true := by decide +kernel
private theorem tagOK14 : checkTags B14 models tag14 = true := by decide +kernel
private theorem deg14 : degree B14 0 = 4 := by decide +kernel
private theorem score14 : evalTaggedGroups groups B14 tag14 = -336855339710010053756928 := by decide +kernel

theorem checked14 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 14))) < 0 := by
  change evalPreparedRows rows (matrix 9 1694566475) < 0
  have eq : B14 = matrix 9 1694566475 := paddedMatrix_eq pad14
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B14 tag14 deg14 modelsChecked tagOK14, score14]
  decide +kernel

private def B15 : AdjMatrix 9 := paddedMatrix 9 28703174451912306491934
private def tag15 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 5, 6, 3, 4]), (34028, [0, 7, 5, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad15 : checkPaddedMatrix 9 1694568523 28703174451912306491934 = true := by decide +kernel
private theorem tagOK15 : checkTags B15 models tag15 = true := by decide +kernel
private theorem deg15 : degree B15 0 = 4 := by decide +kernel
private theorem score15 : evalTaggedGroups groups B15 tag15 = -3641645959291335207299616 := by decide +kernel

theorem checked15 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 15))) < 0 := by
  change evalPreparedRows rows (matrix 9 1694568523) < 0
  have eq : B15 = matrix 9 1694568523 := paddedMatrix_eq pad15
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B15 tag15 deg15 modelsChecked tagOK15, score15]
  decide +kernel

end DegreeFourStarNinetyOne
