import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B500 : AdjMatrix 9 := paddedMatrix 9 1088731889129036724961822
private def tag500 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (34227, [0, 3, 4, 5, 7, 1, 2]), (101740, [0, 5, 8, 1, 2, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101740, [0, 6, 8, 1, 2, 3, 4]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad500 : checkPaddedMatrix 9 61791297611 1088731889129036724961822 = true := by decide +kernel
private theorem tagOK500 : checkTags B500 models tag500 = true := by decide +kernel
private theorem deg500 : degree B500 0 = 4 := by decide +kernel
private theorem score500 : evalTaggedGroups groups B500 tag500 = -21219090550019378338320576 := by decide +kernel

theorem checked500 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 500))) < 0 := by
  change evalPreparedRows rows (matrix 9 61791297611) < 0
  have eq : B500 = matrix 9 61791297611 := paddedMatrix_eq pad500
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B500 tag500 deg500 modelsChecked tagOK500, score500]
  decide +kernel

private def B501 : AdjMatrix 9 := paddedMatrix 9 1098102690721822352343582
private def tag501 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (34028, [0, 5, 8, 3, 4, 1, 2]), (33877, [0, 4, 6, 7, 1, 2, 3]), (34028, [0, 6, 8, 3, 4, 1, 2]), (34028, [0, 7, 8, 3, 4, 1, 2])]
  | _ => []

private theorem pad501 : checkPaddedMatrix 9 62311120971 1098102690721822352343582 = true := by decide +kernel
private theorem tagOK501 : checkTags B501 models tag501 = true := by decide +kernel
private theorem deg501 : degree B501 0 = 4 := by decide +kernel
private theorem score501 : evalTaggedGroups groups B501 tag501 = -336869474131964183303088 := by decide +kernel

theorem checked501 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 501))) < 0 := by
  change evalPreparedRows rows (matrix 9 62311120971) < 0
  have eq : B501 = matrix 9 62311120971 := paddedMatrix_eq pad501
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B501 tag501 deg501 modelsChecked tagOK501, score501]
  decide +kernel

end DegreeFourStarNinetyOne
