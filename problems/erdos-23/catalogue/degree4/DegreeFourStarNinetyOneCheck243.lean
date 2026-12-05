import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B486 : AdjMatrix 9 := paddedMatrix 9 946986953979124745765406
private def tag486 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33955, [0, 3, 4, 7, 5, 1, 2]), (33877, [0, 3, 5, 8, 1, 2, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (34028, [0, 6, 8, 3, 4, 1, 2]), (34028, [0, 7, 8, 3, 4, 1, 2])]
  | _ => []

private theorem pad486 : checkPaddedMatrix 9 53721178187 946986953979124745765406 = true := by decide +kernel
private theorem tagOK486 : checkTags B486 models tag486 = true := by decide +kernel
private theorem deg486 : degree B486 0 = 4 := by decide +kernel
private theorem score486 : evalTaggedGroups groups B486 tag486 = -336850791508620761536368 := by decide +kernel

theorem checked486 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 486))) < 0 := by
  change evalPreparedRows rows (matrix 9 53721178187) < 0
  have eq : B486 = matrix 9 53721178187 := paddedMatrix_eq pad486
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B486 tag486 deg486 modelsChecked tagOK486, score486]
  decide +kernel

private def B487 : AdjMatrix 9 := paddedMatrix 9 946986954262794450764318
private def tag487 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33877, [0, 4, 6, 7, 1, 2, 3]), (34028, [0, 6, 8, 3, 4, 1, 2]), (34028, [0, 7, 8, 3, 4, 1, 2])]
  | _ => []

private theorem pad487 : checkPaddedMatrix 9 53721186379 946986954262794450764318 = true := by decide +kernel
private theorem tagOK487 : checkTags B487 models tag487 = true := by decide +kernel
private theorem deg487 : degree B487 0 = 4 := by decide +kernel
private theorem score487 : evalTaggedGroups groups B487 tag487 = -336861155931260561186544 := by decide +kernel

theorem checked487 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 487))) < 0 := by
  change evalPreparedRows rows (matrix 9 53721186379) < 0
  have eq : B487 = matrix 9 53721186379 := paddedMatrix_eq pad487
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B487 tag487 deg487 modelsChecked tagOK487, score487]
  decide +kernel

end DegreeFourStarNinetyOne
