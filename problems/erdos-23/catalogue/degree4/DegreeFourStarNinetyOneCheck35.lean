import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B70 : AdjMatrix 9 := paddedMatrix 9 66205545260175447278110
private def tag70 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 5, 6, 1, 3, 4, 2]), (36216, [0, 5, 7, 1, 3, 4, 2]), (101752, [0, 8, 5, 1, 4, 2, 3]), (34227, [0, 1, 3, 6, 7, 2, 4]), (36344, [0, 8, 6, 1, 3, 2, 4]), (36344, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad70 : checkPaddedMatrix 9 3779414091 66205545260175447278110 = true := by decide +kernel
private theorem tagOK70 : checkTags B70 models tag70 = true := by decide +kernel
private theorem deg70 : degree B70 0 = 4 := by decide +kernel
private theorem score70 : evalTaggedGroups groups B70 tag70 = -4078900289316669992028288 := by decide +kernel

theorem checked70 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 70))) < 0 := by
  change evalPreparedRows rows (matrix 9 3779414091) < 0
  have eq : B70 = matrix 9 3779414091 := paddedMatrix_eq pad70
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B70 tag70 deg70 modelsChecked tagOK70, score70]
  decide +kernel

private def B71 : AdjMatrix 9 := paddedMatrix 9 66205581075671530537502
private def tag71 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 3, 1, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 2, 3, 5, 6, 1, 4]), (36216, [0, 5, 7, 3, 1, 2, 4]), (36344, [0, 8, 5, 2, 3, 1, 4]), (36216, [0, 6, 7, 3, 1, 2, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad71 : checkPaddedMatrix 9 3779473483 66205581075671530537502 = true := by decide +kernel
private theorem tagOK71 : checkTags B71 models tag71 = true := by decide +kernel
private theorem deg71 : degree B71 0 = 4 := by decide +kernel
private theorem score71 : evalTaggedGroups groups B71 tag71 = -3764853550945380499996896 := by decide +kernel

theorem checked71 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 71))) < 0 := by
  change evalPreparedRows rows (matrix 9 3779473483) < 0
  have eq : B71 = matrix 9 3779473483 := paddedMatrix_eq pad71
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B71 tag71 deg71 modelsChecked tagOK71, score71]
  decide +kernel

end DegreeFourStarNinetyOne
