import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B66 : AdjMatrix 9 := paddedMatrix 9 66205472637423859515934
private def tag66 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 1, 2, 3, 4]), (36344, [0, 8, 6, 1, 2, 3, 4]), (36344, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad66 : checkPaddedMatrix 9 3779266635 66205472637423859515934 = true := by decide +kernel
private theorem tagOK66 : checkTags B66 models tag66 = true := by decide +kernel
private theorem deg66 : degree B66 0 = 4 := by decide +kernel
private theorem score66 : evalTaggedGroups groups B66 tag66 = -4818831267794833449442800 := by decide +kernel

theorem checked66 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 66))) < 0 := by
  change evalPreparedRows rows (matrix 9 3779266635) < 0
  have eq : B66 = matrix 9 3779266635 := paddedMatrix_eq pad66
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B66 tag66 deg66 modelsChecked tagOK66, score66]
  decide +kernel

private def B67 : AdjMatrix 9 := paddedMatrix 9 66205473202572836192798
private def tag67 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 5, 6, 1, 2, 4, 3]), (36216, [0, 5, 7, 1, 3, 4, 2]), (101752, [0, 8, 5, 1, 4, 2, 3]), (36216, [0, 7, 6, 1, 2, 3, 4]), (36344, [0, 8, 6, 1, 2, 3, 4]), (36344, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad67 : checkPaddedMatrix 9 3779283019 66205473202572836192798 = true := by decide +kernel
private theorem tagOK67 : checkTags B67 models tag67 = true := by decide +kernel
private theorem deg67 : degree B67 0 = 4 := by decide +kernel
private theorem score67 : evalTaggedGroups groups B67 tag67 = -336853760881312665878688 := by decide +kernel

theorem checked67 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 67))) < 0 := by
  change evalPreparedRows rows (matrix 9 3779283019) < 0
  have eq : B67 = matrix 9 3779283019 := paddedMatrix_eq pad67
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B67 tag67 deg67 modelsChecked tagOK67, score67]
  decide +kernel

end DegreeFourStarNinetyOne
