import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B492 : AdjMatrix 9 := paddedMatrix 9 1003895020122989492765214
private def tag492 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36076, [0, 7, 5, 4, 1, 3, 2]), (33965, [0, 4, 8, 2, 5, 1, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (36076, [0, 8, 6, 3, 2, 4, 1]), (101740, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad492 : checkPaddedMatrix 9 56996675659 1003895020122989492765214 = true := by decide +kernel
private theorem tagOK492 : checkTags B492 models tag492 = true := by decide +kernel
private theorem deg492 : degree B492 0 = 4 := by decide +kernel
private theorem score492 : evalTaggedGroups groups B492 tag492 = -9979161876450840418883568 := by decide +kernel

theorem checked492 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 492))) < 0 := by
  change evalPreparedRows rows (matrix 9 56996675659) < 0
  have eq : B492 = matrix 9 56996675659 := paddedMatrix_eq pad492
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B492 tag492 deg492 modelsChecked tagOK492, score492]
  decide +kernel

private def B493 : AdjMatrix 9 := paddedMatrix 9 1003895598835541609873950
private def tag493 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36076, [0, 7, 5, 4, 1, 3, 2]), (33965, [0, 4, 8, 2, 5, 1, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (36076, [0, 8, 6, 3, 2, 4, 1]), (101740, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad493 : checkPaddedMatrix 9 56997724235 1003895598835541609873950 = true := by decide +kernel
private theorem tagOK493 : checkTags B493 models tag493 = true := by decide +kernel
private theorem deg493 : degree B493 0 = 4 := by decide +kernel
private theorem score493 : evalTaggedGroups groups B493 tag493 = -336856094192529424949616 := by decide +kernel

theorem checked493 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 493))) < 0 := by
  change evalPreparedRows rows (matrix 9 56997724235) < 0
  have eq : B493 = matrix 9 56997724235 := paddedMatrix_eq pad493
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B493 tag493 deg493 modelsChecked tagOK493, score493]
  decide +kernel

end DegreeFourStarNinetyOne
