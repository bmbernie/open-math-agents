import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B38 : AdjMatrix 9 := paddedMatrix 9 56724677102049299874334
private def tag38 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 4, 3]), (36216, [0, 6, 8, 2, 3, 4, 1]), (36216, [0, 8, 7, 2, 1, 3, 4])]
  | _ => []

private theorem pad38 : checkPaddedMatrix 9 3235514443 56724677102049299874334 = true := by decide +kernel
private theorem tagOK38 : checkTags B38 models tag38 = true := by decide +kernel
private theorem deg38 : degree B38 0 = 4 := by decide +kernel
private theorem score38 : evalTaggedGroups groups B38 tag38 = -336857795295350501370816 := by decide +kernel

theorem checked38 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 38))) < 0 := by
  change evalPreparedRows rows (matrix 9 3235514443) < 0
  have eq : B38 = matrix 9 3235514443 := paddedMatrix_eq pad38
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B38 tag38 deg38 modelsChecked tagOK38, score38]
  decide +kernel

private def B39 : AdjMatrix 9 := paddedMatrix 9 56760739671684568957470
private def tag39 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 1, 2, 3, 4]), (36216, [0, 8, 6, 2, 1, 3, 4]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad39 : checkPaddedMatrix 9 3242395723 56760739671684568957470 = true := by decide +kernel
private theorem tagOK39 : checkTags B39 models tag39 = true := by decide +kernel
private theorem deg39 : degree B39 0 = 4 := by decide +kernel
private theorem score39 : evalTaggedGroups groups B39 tag39 = -336850216196656759957296 := by decide +kernel

theorem checked39 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 39))) < 0 := by
  change evalPreparedRows rows (matrix 9 3242395723) < 0
  have eq : B39 = matrix 9 3242395723 := paddedMatrix_eq pad39
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B39 tag39 deg39 modelsChecked tagOK39, score39]
  decide +kernel

end DegreeFourStarNinetyOne
