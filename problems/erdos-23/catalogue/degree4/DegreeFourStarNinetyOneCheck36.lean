import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B72 : AdjMatrix 9 := paddedMatrix 9 66223919381497602556446
private def tag72 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 2, 1, 3, 4]), (36344, [0, 8, 6, 1, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad72 : checkPaddedMatrix 9 3783460939 66223919381497602556446 = true := by decide +kernel
private theorem tagOK72 : checkTags B72 models tag72 = true := by decide +kernel
private theorem deg72 : degree B72 0 = 4 := by decide +kernel
private theorem score72 : evalTaggedGroups groups B72 tag72 = -336851200461787408185120 := by decide +kernel

theorem checked72 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 72))) < 0 := by
  change evalPreparedRows rows (matrix 9 3783460939) < 0
  have eq : B72 = matrix 9 3783460939 := paddedMatrix_eq pad72
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B72 tag72 deg72 modelsChecked tagOK72, score72]
  decide +kernel

private def B73 : AdjMatrix 9 := paddedMatrix 9 66223955480671947194910
private def tag73 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (33965, [0, 2, 7, 3, 5, 1, 4]), (36070, [0, 8, 2, 5, 1, 3, 4]), (33965, [0, 3, 7, 2, 6, 1, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad73 : checkPaddedMatrix 9 3783528523 66223955480671947194910 = true := by decide +kernel
private theorem tagOK73 : checkTags B73 models tag73 = true := by decide +kernel
private theorem deg73 : degree B73 0 = 4 := by decide +kernel
private theorem score73 : evalTaggedGroups groups B73 tag73 = -1478428147769034064199472 := by decide +kernel

theorem checked73 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 73))) < 0 := by
  change evalPreparedRows rows (matrix 9 3783528523) < 0
  have eq : B73 = matrix 9 3783528523 := paddedMatrix_eq pad73
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B73 tag73 deg73 modelsChecked tagOK73, score73]
  decide +kernel

end DegreeFourStarNinetyOne
