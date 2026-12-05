import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B488 : AdjMatrix 9 := paddedMatrix 9 947171426198335114183198
private def tag488 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 2, 7, 1, 3, 4]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 2, 4, 1, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33955, [0, 2, 4, 6, 7, 1, 3]), (34028, [0, 6, 8, 3, 4, 1, 2]), (34028, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad488 : checkPaddedMatrix 9 53763129419 947171426198335114183198 = true := by decide +kernel
private theorem tagOK488 : checkTags B488 models tag488 = true := by decide +kernel
private theorem deg488 : degree B488 0 = 4 := by decide +kernel
private theorem score488 : evalTaggedGroups groups B488 tag488 = -336853678136954469698592 := by decide +kernel

theorem checked488 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 488))) < 0 := by
  change evalPreparedRows rows (matrix 9 53763129419) < 0
  have eq : B488 = matrix 9 53763129419 := paddedMatrix_eq pad488
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B488 tag488 deg488 modelsChecked tagOK488, score488]
  decide +kernel

private def B489 : AdjMatrix 9 := paddedMatrix 9 947281889999613054960158
private def tag489 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (34028, [0, 7, 5, 1, 4, 2, 3]), (33955, [0, 1, 3, 8, 5, 2, 4]), (33955, [0, 2, 4, 7, 6, 1, 3]), (34028, [0, 8, 6, 2, 3, 1, 4]), (34028, [0, 7, 8, 3, 4, 1, 2])]
  | _ => []

private theorem pad489 : checkPaddedMatrix 9 53787887691 947281889999613054960158 = true := by decide +kernel
private theorem tagOK489 : checkTags B489 models tag489 = true := by decide +kernel
private theorem deg489 : degree B489 0 = 4 := by decide +kernel
private theorem score489 : evalTaggedGroups groups B489 tag489 = -336857338364977311229152 := by decide +kernel

theorem checked489 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 489))) < 0 := by
  change evalPreparedRows rows (matrix 9 53787887691) < 0
  have eq : B489 = matrix 9 53787887691 := paddedMatrix_eq pad489
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B489 tag489 deg489 modelsChecked tagOK489, score489]
  decide +kernel

end DegreeFourStarNinetyOne
