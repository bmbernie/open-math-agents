import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B68 : AdjMatrix 9 := paddedMatrix 9 66205508877339979088414
private def tag68 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33965, [0, 3, 7, 1, 5, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 3, 7, 1, 6, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36344, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad68 : checkPaddedMatrix 9 3779338315 66205508877339979088414 = true := by decide +kernel
private theorem tagOK68 : checkTags B68 models tag68 = true := by decide +kernel
private theorem deg68 : degree B68 0 = 4 := by decide +kernel
private theorem score68 : evalTaggedGroups groups B68 tag68 = -6895081470411753024502368 := by decide +kernel

theorem checked68 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 68))) < 0 := by
  change evalPreparedRows rows (matrix 9 3779338315) < 0
  have eq : B68 = matrix 9 3779338315 := paddedMatrix_eq pad68
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B68 tag68 deg68 modelsChecked tagOK68, score68]
  decide +kernel

private def B69 : AdjMatrix 9 := paddedMatrix 9 66205544695026470601246
private def tag69 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 3, 5, 2, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 1, 3, 6, 7, 2, 4]), (36344, [0, 8, 6, 1, 3, 2, 4]), (36344, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad69 : checkPaddedMatrix 9 3779397707 66205544695026470601246 = true := by decide +kernel
private theorem tagOK69 : checkTags B69 models tag69 = true := by decide +kernel
private theorem deg69 : degree B69 0 = 4 := by decide +kernel
private theorem score69 : evalTaggedGroups groups B69 tag69 = -6243535402185546228405312 := by decide +kernel

theorem checked69 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 69))) < 0 := by
  change evalPreparedRows rows (matrix 9 3779397707) < 0
  have eq : B69 = matrix 9 3779397707 := paddedMatrix_eq pad69
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B69 tag69 deg69 modelsChecked tagOK69, score69]
  decide +kernel

end DegreeFourStarNinetyOne
