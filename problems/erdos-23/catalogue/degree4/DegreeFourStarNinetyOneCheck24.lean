import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B48 : AdjMatrix 9 := paddedMatrix 9 57185922273907516391966
private def tag48 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (36216, [0, 6, 8, 3, 2, 4, 1]), (36216, [0, 7, 8, 3, 2, 4, 1])]
  | _ => []

private theorem pad48 : checkPaddedMatrix 9 3340503115 57185922273907516391966 = true := by decide +kernel
private theorem tagOK48 : checkTags B48 models tag48 = true := by decide +kernel
private theorem deg48 : degree B48 0 = 4 := by decide +kernel
private theorem score48 : evalTaggedGroups groups B48 tag48 = -336846372983554797567648 := by decide +kernel

theorem checked48 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 48))) < 0 := by
  change evalPreparedRows rows (matrix 9 3340503115) < 0
  have eq : B48 = matrix 9 3340503115 := paddedMatrix_eq pad48
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B48 tag48 deg48 modelsChecked tagOK48, score48]
  decide +kernel

private def B49 : AdjMatrix 9 := paddedMatrix 9 57354172243581784637982
private def tag49 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 6, 7, 1, 3, 2, 4]), (36216, [0, 6, 8, 2, 3, 4, 1]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad49 : checkPaddedMatrix 9 3378120779 57354172243581784637982 = true := by decide +kernel
private theorem tagOK49 : checkTags B49 models tag49 = true := by decide +kernel
private theorem deg49 : degree B49 0 = 4 := by decide +kernel
private theorem score49 : evalTaggedGroups groups B49 tag49 = -8276738377051149908317848 := by decide +kernel

theorem checked49 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 49))) < 0 := by
  change evalPreparedRows rows (matrix 9 3378120779) < 0
  have eq : B49 = matrix 9 3378120779 := paddedMatrix_eq pad49
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B49 tag49 deg49 modelsChecked tagOK49, score49]
  decide +kernel

end DegreeFourStarNinetyOne
