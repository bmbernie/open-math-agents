import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B252 : AdjMatrix 9 := paddedMatrix 9 141911669414361907528222
private def tag252 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36070, [0, 7, 3, 5, 1, 4, 2]), (101606, [0, 8, 3, 5, 1, 2, 4]), (36070, [0, 7, 4, 6, 1, 3, 2]), (101606, [0, 8, 4, 6, 1, 2, 3]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad252 : checkPaddedMatrix 9 8109170763 141911669414361907528222 = true := by decide +kernel
private theorem tagOK252 : checkTags B252 models tag252 = true := by decide +kernel
private theorem deg252 : degree B252 0 = 4 := by decide +kernel
private theorem score252 : evalTaggedGroups groups B252 tag252 = -9313461776434559442931584 := by decide +kernel

theorem checked252 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 252))) < 0 := by
  change evalPreparedRows rows (matrix 9 8109170763) < 0
  have eq : B252 = matrix 9 8109170763 := paddedMatrix_eq pad252
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B252 tag252 deg252 modelsChecked tagOK252, score252]
  decide +kernel

private def B253 : AdjMatrix 9 := paddedMatrix 9 141929681985487400993310
private def tag253 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36344, [0, 7, 5, 2, 4, 3, 1]), (101880, [0, 8, 5, 2, 4, 1, 3]), (36344, [0, 7, 6, 3, 4, 2, 1]), (101880, [0, 8, 6, 3, 4, 1, 2]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad253 : checkPaddedMatrix 9 8112590923 141929681985487400993310 = true := by decide +kernel
private theorem tagOK253 : checkTags B253 models tag253 = true := by decide +kernel
private theorem deg253 : degree B253 0 = 4 := by decide +kernel
private theorem score253 : evalTaggedGroups groups B253 tag253 = -2958163604337110695413120 := by decide +kernel

theorem checked253 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 253))) < 0 := by
  change evalPreparedRows rows (matrix 9 8112590923) < 0
  have eq : B253 = matrix 9 8112590923 := paddedMatrix_eq pad253
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B253 tag253 deg253 modelsChecked tagOK253, score253]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B254 : AdjMatrix 9 := paddedMatrix 9 141929717519504187507230
private def tag254 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 3, 4, 2]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101752, [0, 6, 5, 1, 2, 3, 4]), (101752, [0, 7, 5, 2, 1, 3, 4]), (101880, [0, 8, 5, 1, 2, 3, 4]), (481355, [0, 3, 4, 1, 2, 7, 6]), (105976, [0, 8, 6, 1, 3, 4, 2]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad254 : checkPaddedMatrix 9 8112642123 141929717519504187507230 = true := by decide +kernel
private theorem tagOK254 : checkTags B254 models tag254 = true := by decide +kernel
private theorem deg254 : degree B254 0 = 4 := by decide +kernel
private theorem score254 : evalTaggedGroups groups B254 tag254 = -762404731166673338964768 := by decide +kernel

theorem checked254 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 254))) < 0 := by
  change evalPreparedRows rows (matrix 9 8112642123) < 0
  have eq : B254 = matrix 9 8112642123 := paddedMatrix_eq pad254
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B254 tag254 deg254 modelsChecked tagOK254, score254]
  decide +kernel

private def B255 : AdjMatrix 9 := paddedMatrix 9 141929718084653164184094
private def tag255 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 1, 2, 4, 3]), (1246, [0, 6, 1, 3, 4, 2]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(481355, [0, 1, 4, 2, 3, 6, 5]), (481355, [0, 2, 4, 1, 3, 7, 5]), (105976, [0, 8, 5, 1, 2, 4, 3]), (481355, [0, 3, 4, 1, 2, 7, 6]), (105976, [0, 8, 6, 1, 3, 4, 2]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad255 : checkPaddedMatrix 9 8112658507 141929718084653164184094 = true := by decide +kernel
private theorem tagOK255 : checkTags B255 models tag255 = true := by decide +kernel
private theorem deg255 : degree B255 0 = 4 := by decide +kernel
private theorem score255 : evalTaggedGroups groups B255 tag255 = -1119317859251779473681408 := by decide +kernel

theorem checked255 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 255))) < 0 := by
  change evalPreparedRows rows (matrix 9 8112658507) < 0
  have eq : B255 = matrix 9 8112658507 := paddedMatrix_eq pad255
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B255 tag255 deg255 modelsChecked tagOK255, score255]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B256 : AdjMatrix 9 := paddedMatrix 9 141929753548301223215646
private def tag256 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101752, [0, 6, 5, 2, 1, 3, 4]), (101752, [0, 7, 5, 2, 1, 3, 4]), (101880, [0, 8, 5, 1, 2, 3, 4]), (473163, [0, 2, 3, 4, 1, 6, 7]), (105976, [0, 8, 6, 2, 3, 4, 1]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad256 : checkPaddedMatrix 9 8112707659 141929753548301223215646 = true := by decide +kernel
private theorem tagOK256 : checkTags B256 models tag256 = true := by decide +kernel
private theorem deg256 : degree B256 0 = 4 := by decide +kernel
private theorem score256 : evalTaggedGroups groups B256 tag256 = -336853264635219531968352 := by decide +kernel

theorem checked256 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 256))) < 0 := by
  change evalPreparedRows rows (matrix 9 8112707659) < 0
  have eq : B256 = matrix 9 8112707659 := paddedMatrix_eq pad256
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B256 tag256 deg256 modelsChecked tagOK256, score256]
  decide +kernel

private def B257 : AdjMatrix 9 := paddedMatrix 9 141929754324560727376414
private def tag257 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 2, 3, 4, 1]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(473163, [0, 2, 3, 4, 1, 5, 6]), (473163, [0, 2, 3, 4, 1, 5, 7]), (105976, [0, 8, 5, 2, 3, 4, 1]), (473163, [0, 2, 3, 4, 1, 6, 7]), (105976, [0, 8, 6, 2, 3, 4, 1]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad257 : checkPaddedMatrix 9 8112730187 141929754324560727376414 = true := by decide +kernel
private theorem tagOK257 : checkTags B257 models tag257 = true := by decide +kernel
private theorem deg257 : degree B257 0 = 4 := by decide +kernel
private theorem score257 : evalTaggedGroups groups B257 tag257 = -1491582684458307023686656 := by decide +kernel

theorem checked257 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 257))) < 0 := by
  change evalPreparedRows rows (matrix 9 8112730187) < 0
  have eq : B257 = matrix 9 8112730187 := paddedMatrix_eq pad257
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B257 tag257 deg257 modelsChecked tagOK257, score257]
  decide +kernel

end DegreeFourStarNinetyOne
