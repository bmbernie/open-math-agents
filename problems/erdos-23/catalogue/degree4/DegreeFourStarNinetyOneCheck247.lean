import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B494 : AdjMatrix 9 := paddedMatrix 9 1069768347280581109088798
private def tag494 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 1, 8, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (33955, [0, 2, 4, 7, 5, 1, 3]), (34028, [0, 5, 8, 1, 2, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (34028, [0, 6, 8, 1, 3, 2, 4]), (34028, [0, 7, 8, 1, 4, 2, 3])]
  | _ => []

private theorem pad494 : checkPaddedMatrix 9 60700233803 1069768347280581109088798 = true := by decide +kernel
private theorem tagOK494 : checkTags B494 models tag494 = true := by decide +kernel
private theorem deg494 : degree B494 0 = 4 := by decide +kernel
private theorem score494 : evalTaggedGroups groups B494 tag494 = -336857796925477514512416 := by decide +kernel

theorem checked494 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 494))) < 0 := by
  change evalPreparedRows rows (matrix 9 60700233803) < 0
  have eq : B494 = matrix 9 60700233803 := paddedMatrix_eq pad494
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B494 tag494 deg494 modelsChecked tagOK494, score494]
  decide +kernel

private def B495 : AdjMatrix 9 := paddedMatrix 9 1079213224506639773860382
private def tag495 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 2, 8, 1, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33955, [0, 3, 4, 7, 5, 1, 2]), (34028, [0, 5, 8, 2, 3, 1, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (34028, [0, 6, 8, 2, 4, 1, 3]), (34028, [0, 7, 8, 2, 4, 1, 3])]
  | _ => []

private theorem pad495 : checkPaddedMatrix 9 61237370955 1079213224506639773860382 = true := by decide +kernel
private theorem tagOK495 : checkTags B495 models tag495 = true := by decide +kernel
private theorem deg495 : degree B495 0 = 4 := by decide +kernel
private theorem score495 : evalTaggedGroups groups B495 tag495 = -336862189382973493359744 := by decide +kernel

theorem checked495 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 495))) < 0 := by
  change evalPreparedRows rows (matrix 9 61237370955) < 0
  have eq : B495 = matrix 9 61237370955 := paddedMatrix_eq pad495
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B495 tag495 deg495 modelsChecked tagOK495, score495]
  decide +kernel

end DegreeFourStarNinetyOne
