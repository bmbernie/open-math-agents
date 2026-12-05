import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B50 : AdjMatrix 9 := paddedMatrix 9 57482468542364548121118
private def tag50 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36066, [0, 7, 1, 5, 3, 4, 2]), (36066, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 7, 6, 1, 2, 3, 4]), (36216, [0, 8, 6, 2, 1, 3, 4]), (36216, [0, 7, 8, 3, 2, 4, 1])]
  | _ => []

private theorem pad50 : checkPaddedMatrix 9 3405973579 57482468542364548121118 = true := by decide +kernel
private theorem tagOK50 : checkTags B50 models tag50 = true := by decide +kernel
private theorem deg50 : degree B50 0 = 4 := by decide +kernel
private theorem score50 : evalTaggedGroups groups B50 tag50 = -4197700765192674024801936 := by decide +kernel

theorem checked50 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 50))) < 0 := by
  change evalPreparedRows rows (matrix 9 3405973579) < 0
  have eq : B50 = matrix 9 3405973579 := paddedMatrix_eq pad50
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B50 tag50 deg50 modelsChecked tagOK50, score50]
  decide +kernel

private def B51 : AdjMatrix 9 := paddedMatrix 9 66150168645101704053278
private def tag51 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33955, [0, 2, 3, 5, 7, 1, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33955, [0, 2, 3, 6, 7, 1, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36070, [0, 8, 2, 7, 1, 3, 4])]
  | _ => []

private theorem pad51 : checkPaddedMatrix 9 3766755403 66150168645101704053278 = true := by decide +kernel
private theorem tagOK51 : checkTags B51 models tag51 = true := by decide +kernel
private theorem deg51 : degree B51 0 = 4 := by decide +kernel
private theorem score51 : evalTaggedGroups groups B51 tag51 = -5186041229316581857456704 := by decide +kernel

theorem checked51 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 51))) < 0 := by
  change evalPreparedRows rows (matrix 9 3766755403) < 0
  have eq : B51 = matrix 9 3766755403 := paddedMatrix_eq pad51
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B51 tag51 deg51 modelsChecked tagOK51, score51]
  decide +kernel

end DegreeFourStarNinetyOne
