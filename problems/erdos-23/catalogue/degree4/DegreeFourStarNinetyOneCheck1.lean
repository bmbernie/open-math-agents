import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B2 : AdjMatrix 9 := paddedMatrix 9 28389827645761424654878
private def tag2 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36066, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad2 : checkPaddedMatrix 9 1623728203 28389827645761424654878 = true := by decide +kernel
private theorem tagOK2 : checkTags B2 models tag2 = true := by decide +kernel
private theorem deg2 : degree B2 0 = 4 := by decide +kernel
private theorem score2 : evalTaggedGroups groups B2 tag2 = -17869325966334342107423424 := by decide +kernel

theorem checked2 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 2))) < 0 := by
  change evalPreparedRows rows (matrix 9 1623728203) < 0
  have eq : B2 = matrix 9 1623728203 := paddedMatrix_eq pad2
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B2 tag2 deg2 modelsChecked tagOK2, score2]
  decide +kernel

private def B3 : AdjMatrix 9 := paddedMatrix 9 28390406358313541763614
private def tag3 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36066, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad3 : checkPaddedMatrix 9 1624776779 28390406358313541763614 = true := by decide +kernel
private theorem tagOK3 : checkTags B3 models tag3 = true := by decide +kernel
private theorem deg3 : degree B3 0 = 4 := by decide +kernel
private theorem score3 : evalTaggedGroups groups B3 tag3 = -336860395725606182571456 := by decide +kernel

theorem checked3 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 3))) < 0 := by
  change evalPreparedRows rows (matrix 9 1624776779) < 0
  have eq : B3 = matrix 9 1624776779 := paddedMatrix_eq pad3
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B3 tag3 deg3 modelsChecked tagOK3, score3]
  decide +kernel

end DegreeFourStarNinetyOne
