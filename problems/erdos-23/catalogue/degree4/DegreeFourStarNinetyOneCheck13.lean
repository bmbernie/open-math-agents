import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B26 : AdjMatrix 9 := paddedMatrix 9 29240471901838953087518
private def tag26 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (34028, [0, 5, 7, 1, 2, 3, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (34028, [0, 6, 7, 1, 2, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad26 : checkPaddedMatrix 9 1816268875 29240471901838953087518 = true := by decide +kernel
private theorem tagOK26 : checkTags B26 models tag26 = true := by decide +kernel
private theorem deg26 : degree B26 0 = 4 := by decide +kernel
private theorem score26 : evalTaggedGroups groups B26 tag26 = -336863183901314365469520 := by decide +kernel

theorem checked26 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 26))) < 0 := by
  change evalPreparedRows rows (matrix 9 1816268875) < 0
  have eq : B26 = matrix 9 1816268875 := paddedMatrix_eq pad26
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B26 tag26 deg26 modelsChecked tagOK26, score26]
  decide +kernel

private def B27 : AdjMatrix 9 := paddedMatrix 9 29295812063708508996126
private def tag27 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (34028, [0, 7, 5, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34028, [0, 7, 6, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad27 : checkPaddedMatrix 9 1828849739 29295812063708508996126 = true := by decide +kernel
private theorem tagOK27 : checkTags B27 models tag27 = true := by decide +kernel
private theorem deg27 : degree B27 0 = 4 := by decide +kernel
private theorem score27 : evalTaggedGroups groups B27 tag27 = -336864325133348382391488 := by decide +kernel

theorem checked27 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 27))) < 0 := by
  change evalPreparedRows rows (matrix 9 1828849739) < 0
  have eq : B27 = matrix 9 1828849739 := paddedMatrix_eq pad27
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B27 tag27 deg27 modelsChecked tagOK27, score27]
  decide +kernel

end DegreeFourStarNinetyOne
