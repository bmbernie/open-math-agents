import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B28 : AdjMatrix 9 := paddedMatrix 9 29295812134077261546014
private def tag28 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (34028, [0, 7, 5, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (34028, [0, 7, 6, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad28 : checkPaddedMatrix 9 1828851787 29295812134077261546014 = true := by decide +kernel
private theorem tagOK28 : checkTags B28 models tag28 = true := by decide +kernel
private theorem deg28 : degree B28 0 = 4 := by decide +kernel
private theorem score28 : evalTaggedGroups groups B28 tag28 = -336857348072495594699424 := by decide +kernel

theorem checked28 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 28))) < 0 := by
  change evalPreparedRows rows (matrix 9 1828851787) < 0
  have eq : B28 = matrix 9 1828851787 := paddedMatrix_eq pad28
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B28 tag28 deg28 modelsChecked tagOK28, score28]
  decide +kernel

private def B29 : AdjMatrix 9 := paddedMatrix 9 29296028735668884996638
private def tag29 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 5, 1, 2, 3]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad29 : checkPaddedMatrix 9 1829257291 29296028735668884996638 = true := by decide +kernel
private theorem tagOK29 : checkTags B29 models tag29 = true := by decide +kernel
private theorem deg29 : degree B29 0 = 4 := by decide +kernel
private theorem score29 : evalTaggedGroups groups B29 tag29 = -336850917221009843563824 := by decide +kernel

theorem checked29 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 29))) < 0 := by
  change evalPreparedRows rows (matrix 9 1829257291) < 0
  have eq : B29 = matrix 9 1829257291 := paddedMatrix_eq pad29
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B29 tag29 deg29 modelsChecked tagOK29, score29]
  decide +kernel

end DegreeFourStarNinetyOne
