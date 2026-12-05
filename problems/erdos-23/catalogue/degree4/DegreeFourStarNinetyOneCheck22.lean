import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B44 : AdjMatrix 9 := paddedMatrix 9 56853660199783827259934
private def tag44 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 2, 3, 4, 1]), (34227, [0, 2, 3, 6, 8, 1, 4]), (36216, [0, 7, 8, 2, 3, 4, 1])]
  | _ => []

private theorem pad44 : checkPaddedMatrix 9 3264612427 56853660199783827259934 = true := by decide +kernel
private theorem tagOK44 : checkTags B44 models tag44 = true := by decide +kernel
private theorem deg44 : degree B44 0 = 4 := by decide +kernel
private theorem score44 : evalTaggedGroups groups B44 tag44 = -336856268830535752389840 := by decide +kernel

theorem checked44 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 44))) < 0 := by
  change evalPreparedRows rows (matrix 9 3264612427) < 0
  have eq : B44 = matrix 9 3264612427 := paddedMatrix_eq pad44
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B44 tag44 deg44 modelsChecked tagOK44, score44]
  decide +kernel

private def B45 : AdjMatrix 9 := paddedMatrix 9 57075025623489056096798
private def tag45 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36076, [0, 7, 5, 1, 2, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (34227, [0, 2, 3, 6, 8, 1, 4]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad45 : checkPaddedMatrix 9 3314944075 57075025623489056096798 = true := by decide +kernel
private theorem tagOK45 : checkTags B45 models tag45 = true := by decide +kernel
private theorem deg45 : degree B45 0 = 4 := by decide +kernel
private theorem score45 : evalTaggedGroups groups B45 tag45 = -336855118620731302697040 := by decide +kernel

theorem checked45 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 45))) < 0 := by
  change evalPreparedRows rows (matrix 9 3314944075) < 0
  have eq : B45 = matrix 9 3314944075 := paddedMatrix_eq pad45
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B45 tag45 deg45 modelsChecked tagOK45, score45]
  decide +kernel

end DegreeFourStarNinetyOne
