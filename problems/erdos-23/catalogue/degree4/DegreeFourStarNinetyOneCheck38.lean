import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B76 : AdjMatrix 9 := paddedMatrix 9 66224027819745273578014
private def tag76 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 3, 1, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 2, 3, 5, 6, 1, 4]), (34227, [0, 2, 3, 5, 7, 1, 4]), (36344, [0, 8, 5, 2, 3, 1, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad76 : checkPaddedMatrix 9 3783667787 66224027819745273578014 = true := by decide +kernel
private theorem tagOK76 : checkTags B76 models tag76 = true := by decide +kernel
private theorem deg76 : degree B76 0 = 4 := by decide +kernel
private theorem score76 : evalTaggedGroups groups B76 tag76 = -7984019757766769119802448 := by decide +kernel

theorem checked76 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 76))) < 0 := by
  change evalPreparedRows rows (matrix 9 3783667787) < 0
  have eq : B76 = matrix 9 3783667787 := paddedMatrix_eq pad76
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B76 tag76 deg76 modelsChecked tagOK76, score76]
  decide +kernel

private def B77 : AdjMatrix 9 := paddedMatrix 9 66224534193224064303646
private def tag77 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 2, 3, 1, 4]), (33965, [0, 2, 7, 3, 5, 1, 4]), (36070, [0, 8, 2, 5, 1, 3, 4]), (33965, [0, 3, 7, 2, 6, 1, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad77 : checkPaddedMatrix 9 3784577099 66224534193224064303646 = true := by decide +kernel
private theorem tagOK77 : checkTags B77 models tag77 = true := by decide +kernel
private theorem deg77 : degree B77 0 = 4 := by decide +kernel
private theorem score77 : evalTaggedGroups groups B77 tag77 = -9476119298964223328250384 := by decide +kernel

theorem checked77 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 77))) < 0 := by
  change evalPreparedRows rows (matrix 9 3784577099) < 0
  have eq : B77 = matrix 9 3784577099 := paddedMatrix_eq pad77
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B77 tag77 deg77 modelsChecked tagOK77, score77]
  decide +kernel

end DegreeFourStarNinetyOne
