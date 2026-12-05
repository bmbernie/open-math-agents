import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B74 : AdjMatrix 9 := paddedMatrix 9 66223991579837710385694
private def tag74 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 1, 2, 3, 4]), (36216, [0, 7, 5, 2, 1, 3, 4]), (36344, [0, 8, 5, 1, 2, 3, 4]), (36216, [0, 7, 6, 3, 1, 2, 4]), (36344, [0, 8, 6, 1, 3, 2, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad74 : checkPaddedMatrix 9 3783596107 66223991579837710385694 = true := by decide +kernel
private theorem tagOK74 : checkTags B74 models tag74 = true := by decide +kernel
private theorem deg74 : degree B74 0 = 4 := by decide +kernel
private theorem score74 : evalTaggedGroups groups B74 tag74 = -336849441969425958213696 := by decide +kernel

theorem checked74 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 74))) < 0 := by
  change evalPreparedRows rows (matrix 9 3783596107) < 0
  have eq : B74 = matrix 9 3783596107 := paddedMatrix_eq pad74
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B74 tag74 deg74 modelsChecked tagOK74, score74]
  decide +kernel

private def B75 : AdjMatrix 9 := paddedMatrix 9 66224027467897249350174
private def tag75 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad75 : checkPaddedMatrix 9 3783657547 66224027467897249350174 = true := by decide +kernel
private theorem tagOK75 : checkTags B75 models tag75 = true := by decide +kernel
private theorem deg75 : degree B75 0 = 4 := by decide +kernel
private theorem score75 : evalTaggedGroups groups B75 tag75 = -8873022889163933644063968 := by decide +kernel

theorem checked75 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 75))) < 0 := by
  change evalPreparedRows rows (matrix 9 3783657547) < 0
  have eq : B75 = matrix 9 3783657547 := paddedMatrix_eq pad75
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B75 tag75 deg75 modelsChecked tagOK75, score75]
  decide +kernel

end DegreeFourStarNinetyOne
