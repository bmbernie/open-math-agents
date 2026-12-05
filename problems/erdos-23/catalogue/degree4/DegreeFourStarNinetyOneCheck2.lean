import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B4 : AdjMatrix 9 := paddedMatrix 9 28408058001561609454110
private def tag4 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad4 : checkPaddedMatrix 9 1627523147 28408058001561609454110 = true := by decide +kernel
private theorem tagOK4 : checkTags B4 models tag4 = true := by decide +kernel
private theorem deg4 : degree B4 0 = 4 := by decide +kernel
private theorem score4 : evalTaggedGroups groups B4 tag4 = -336847908033143161985664 := by decide +kernel

theorem checked4 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 4))) < 0 := by
  change evalPreparedRows rows (matrix 9 1627523147) < 0
  have eq : B4 = matrix 9 1627523147 := paddedMatrix_eq pad4
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B4 tag4 deg4 modelsChecked tagOK4, score4]
  decide +kernel

private def B5 : AdjMatrix 9 := paddedMatrix 9 28408058071930362003998
private def tag5 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (33955, [0, 2, 3, 7, 5, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad5 : checkPaddedMatrix 9 1627525195 28408058071930362003998 = true := by decide +kernel
private theorem tagOK5 : checkTags B5 models tag5 = true := by decide +kernel
private theorem deg5 : degree B5 0 = 4 := by decide +kernel
private theorem score5 : evalTaggedGroups groups B5 tag5 = -336846468795471147532608 := by decide +kernel

theorem checked5 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 5))) < 0 := by
  change evalPreparedRows rows (matrix 9 1627525195) < 0
  have eq : B5 = matrix 9 1627525195 := paddedMatrix_eq pad5
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B5 tag5 deg5 modelsChecked tagOK5, score5]
  decide +kernel

end DegreeFourStarNinetyOne
