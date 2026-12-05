import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B6 : AdjMatrix 9 := paddedMatrix 9 28408274673521985454622
private def tag6 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36066, [0, 8, 4, 5, 1, 2, 3]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad6 : checkPaddedMatrix 9 1627930699 28408274673521985454622 = true := by decide +kernel
private theorem tagOK6 : checkTags B6 models tag6 = true := by decide +kernel
private theorem deg6 : degree B6 0 = 4 := by decide +kernel
private theorem score6 : evalTaggedGroups groups B6 tag6 = -336854502046016265939264 := by decide +kernel

theorem checked6 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 6))) < 0 := by
  change evalPreparedRows rows (matrix 9 1627930699) < 0
  have eq : B6 = matrix 9 1627930699 := paddedMatrix_eq pad6
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B6 tag6 deg6 modelsChecked tagOK6, score6]
  decide +kernel

private def B7 : AdjMatrix 9 := paddedMatrix 9 28408636714113726562846
private def tag7 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 2, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad7 : checkPaddedMatrix 9 1628571723 28408636714113726562846 = true := by decide +kernel
private theorem tagOK7 : checkTags B7 models tag7 = true := by decide +kernel
private theorem deg7 : degree B7 0 = 4 := by decide +kernel
private theorem score7 : evalTaggedGroups groups B7 tag7 = -336848752454988276523440 := by decide +kernel

theorem checked7 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 7))) < 0 := by
  change evalPreparedRows rows (matrix 9 1628571723) < 0
  have eq : B7 = matrix 9 1628571723 := paddedMatrix_eq pad7
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B7 tag7 deg7 modelsChecked tagOK7, score7]
  decide +kernel

end DegreeFourStarNinetyOne
