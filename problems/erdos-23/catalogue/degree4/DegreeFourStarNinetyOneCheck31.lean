import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B62 : AdjMatrix 9 := paddedMatrix 9 66169374250102082208286
private def tag62 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 4, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad62 : checkPaddedMatrix 9 3772325963 66169374250102082208286 = true := by decide +kernel
private theorem tagOK62 : checkTags B62 models tag62 = true := by decide +kernel
private theorem deg62 : degree B62 0 = 4 := by decide +kernel
private theorem score62 : evalTaggedGroups groups B62 tag62 = -336856690599345685331856 := by decide +kernel

theorem checked62 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 62))) < 0 := by
  change evalPreparedRows rows (matrix 9 3772325963) < 0
  have eq : B62 = matrix 9 3772325963 := paddedMatrix_eq pad62
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B62 tag62 deg62 modelsChecked tagOK62, score62]
  decide +kernel

private def B63 : AdjMatrix 9 := paddedMatrix 9 66169410067788590432798
private def tag63 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 4, 3]), (101752, [0, 8, 6, 2, 4, 1, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad63 : checkPaddedMatrix 9 3772385355 66169410067788590432798 = true := by decide +kernel
private theorem tagOK63 : checkTags B63 models tag63 = true := by decide +kernel
private theorem deg63 : degree B63 0 = 4 := by decide +kernel
private theorem score63 : evalTaggedGroups groups B63 tag63 = -336853751386620008521008 := by decide +kernel

theorem checked63 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 63))) < 0 := by
  change evalPreparedRows rows (matrix 9 3772385355) < 0
  have eq : B63 = matrix 9 3772385355 := paddedMatrix_eq pad63
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B63 tag63 deg63 modelsChecked tagOK63, score63]
  decide +kernel

end DegreeFourStarNinetyOne
