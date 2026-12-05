import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B8 : AdjMatrix 9 := paddedMatrix 9 28408708771716337648158
private def tag8 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 3, 2, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad8 : checkPaddedMatrix 9 1628702795 28408708771716337648158 = true := by decide +kernel
private theorem tagOK8 : checkTags B8 models tag8 = true := by decide +kernel
private theorem deg8 : degree B8 0 = 4 := by decide +kernel
private theorem score8 : evalTaggedGroups groups B8 tag8 = -336849909049784491517376 := by decide +kernel

theorem checked8 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 8))) < 0 := by
  change evalPreparedRows rows (matrix 9 1628702795) < 0
  have eq : B8 = matrix 9 1628702795 := paddedMatrix_eq pad8
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B8 tag8 deg8 modelsChecked tagOK8, score8]
  decide +kernel

private def B9 : AdjMatrix 9 := paddedMatrix 9 28408852891293870080542
private def tag9 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 4, 2, 3]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad9 : checkPaddedMatrix 9 1628964939 28408852891293870080542 = true := by decide +kernel
private theorem tagOK9 : checkTags B9 models tag9 = true := by decide +kernel
private theorem deg9 : degree B9 0 = 4 := by decide +kernel
private theorem score9 : evalTaggedGroups groups B9 tag9 = -336856141525847772497184 := by decide +kernel

theorem checked9 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 9))) < 0 := by
  change evalPreparedRows rows (matrix 9 1628964939) < 0
  have eq : B9 = matrix 9 1628964939 := paddedMatrix_eq pad9
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B9 tag9 deg9 modelsChecked tagOK9, score9]
  decide +kernel

end DegreeFourStarNinetyOne
