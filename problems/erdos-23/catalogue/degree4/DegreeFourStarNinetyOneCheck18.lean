import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B36 : AdjMatrix 9 := paddedMatrix 9 47390009868199106429470
private def tag36 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (33965, [0, 1, 8, 3, 5, 2, 4]), (34227, [0, 1, 4, 6, 7, 2, 3]), (36216, [0, 6, 8, 1, 3, 4, 2]), (36216, [0, 7, 8, 1, 3, 4, 2])]
  | _ => []

private theorem pad36 : checkPaddedMatrix 9 2722695243 47390009868199106429470 = true := by decide +kernel
private theorem tagOK36 : checkTags B36 models tag36 = true := by decide +kernel
private theorem deg36 : degree B36 0 = 4 := by decide +kernel
private theorem score36 : evalTaggedGroups groups B36 tag36 = -336849439632701084958240 := by decide +kernel

theorem checked36 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 36))) < 0 := by
  change evalPreparedRows rows (matrix 9 2722695243) < 0
  have eq : B36 = matrix 9 2722695243 := paddedMatrix_eq pad36
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B36 tag36 deg36 modelsChecked tagOK36, score36]
  decide +kernel

private def B37 : AdjMatrix 9 := paddedMatrix 9 56724532982471767441950
private def tag37 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 3, 4]), (34227, [0, 2, 3, 6, 8, 1, 4]), (36216, [0, 8, 7, 2, 1, 3, 4])]
  | _ => []

private theorem pad37 : checkPaddedMatrix 9 3235252299 56724532982471767441950 = true := by decide +kernel
private theorem tagOK37 : checkTags B37 models tag37 = true := by decide +kernel
private theorem deg37 : degree B37 0 = 4 := by decide +kernel
private theorem score37 : evalTaggedGroups groups B37 tag37 = -336860246501801176565376 := by decide +kernel

theorem checked37 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 37))) < 0 := by
  change evalPreparedRows rows (matrix 9 3235252299) < 0
  have eq : B37 = matrix 9 3235252299 := paddedMatrix_eq pad37
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B37 tag37 deg37 modelsChecked tagOK37, score37]
  decide +kernel

end DegreeFourStarNinetyOne
