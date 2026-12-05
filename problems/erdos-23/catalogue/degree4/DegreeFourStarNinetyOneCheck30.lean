import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B60 : AdjMatrix 9 := paddedMatrix 9 66169265948211058000414
private def tag60 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 3, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad60 : checkPaddedMatrix 9 3772123211 66169265948211058000414 = true := by decide +kernel
private theorem tagOK60 : checkTags B60 models tag60 = true := by decide +kernel
private theorem deg60 : degree B60 0 = 4 := by decide +kernel
private theorem score60 : evalTaggedGroups groups B60 tag60 = -9856305463780126821236400 := by decide +kernel

theorem checked60 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 60))) < 0 := by
  change evalPreparedRows rows (matrix 9 3772123211) < 0
  have eq : B60 = matrix 9 3772123211 := paddedMatrix_eq pad60
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B60 tag60 deg60 modelsChecked tagOK60, score60]
  decide +kernel

private def B61 : AdjMatrix 9 := paddedMatrix 9 66169266513360034677278
private def tag61 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101740, [0, 6, 5, 1, 4, 2, 3]), (36216, [0, 5, 7, 1, 2, 4, 3]), (101752, [0, 8, 5, 1, 4, 2, 3]), (36216, [0, 6, 7, 2, 1, 3, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad61 : checkPaddedMatrix 9 3772139595 66169266513360034677278 = true := by decide +kernel
private theorem tagOK61 : checkTags B61 models tag61 = true := by decide +kernel
private theorem deg61 : degree B61 0 = 4 := by decide +kernel
private theorem score61 : evalTaggedGroups groups B61 tag61 = -4906237060660992936551568 := by decide +kernel

theorem checked61 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 61))) < 0 := by
  change evalPreparedRows rows (matrix 9 3772139595) < 0
  have eq : B61 = matrix 9 3772139595 := paddedMatrix_eq pad61
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B61 tag61 deg61 modelsChecked tagOK61, score61]
  decide +kernel

end DegreeFourStarNinetyOne
