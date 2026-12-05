import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B58 : AdjMatrix 9 := paddedMatrix 9 66168831990754202550814
private def tag58 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 2, 4, 5, 6, 1, 3]), (36216, [0, 5, 7, 2, 1, 4, 3]), (101752, [0, 8, 5, 2, 4, 1, 3]), (36216, [0, 6, 7, 2, 1, 4, 3]), (101752, [0, 8, 6, 2, 4, 1, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad58 : checkPaddedMatrix 9 3771355211 66168831990754202550814 = true := by decide +kernel
private theorem tagOK58 : checkTags B58 models tag58 = true := by decide +kernel
private theorem deg58 : degree B58 0 = 4 := by decide +kernel
private theorem score58 : evalTaggedGroups groups B58 tag58 = -1514374845882944755959936 := by decide +kernel

theorem checked58 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 58))) < 0 := by
  change evalPreparedRows rows (matrix 9 3771355211) < 0
  have eq : B58 = matrix 9 3771355211 := paddedMatrix_eq pad58
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B58 tag58 deg58 modelsChecked tagOK58, score58]
  decide +kernel

private def B59 : AdjMatrix 9 := paddedMatrix 9 66169122044124919693854
private def tag59 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 1, 6, 3, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad59 : checkPaddedMatrix 9 3771867211 66169122044124919693854 = true := by decide +kernel
private theorem tagOK59 : checkTags B59 models tag59 = true := by decide +kernel
private theorem deg59 : degree B59 0 = 4 := by decide +kernel
private theorem score59 : evalTaggedGroups groups B59 tag59 = -8921544106608168646035744 := by decide +kernel

theorem checked59 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 59))) < 0 := by
  change evalPreparedRows rows (matrix 9 3771867211) < 0
  have eq : B59 = matrix 9 3771867211 := paddedMatrix_eq pad59
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B59 tag59 deg59 modelsChecked tagOK59, score59]
  decide +kernel

end DegreeFourStarNinetyOne
