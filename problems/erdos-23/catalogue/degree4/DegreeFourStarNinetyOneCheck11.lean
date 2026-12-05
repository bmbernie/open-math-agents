import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B22 : AdjMatrix 9 := paddedMatrix 9 29000876326889904800286
private def tag22 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36066, [0, 8, 4, 5, 1, 2, 3]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad22 : checkPaddedMatrix 9 1762148427 29000876326889904800286 = true := by decide +kernel
private theorem tagOK22 : checkTags B22 models tag22 = true := by decide +kernel
private theorem deg22 : degree B22 0 = 4 := by decide +kernel
private theorem score22 : evalTaggedGroups groups B22 tag22 = -336862970072945568436608 := by decide +kernel

theorem checked22 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 22))) < 0 := by
  change evalPreparedRows rows (matrix 9 1762148427) < 0
  have eq : B22 = matrix 9 1762148427 := paddedMatrix_eq pad22
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B22 tag22 deg22 modelsChecked tagOK22, score22]
  decide +kernel

private def B23 : AdjMatrix 9 := paddedMatrix 9 29001454544661789426206
private def tag23 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 4, 2, 3]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad23 : checkPaddedMatrix 9 1763182667 29001454544661789426206 = true := by decide +kernel
private theorem tagOK23 : checkTags B23 models tag23 = true := by decide +kernel
private theorem deg23 : degree B23 0 = 4 := by decide +kernel
private theorem score23 : evalTaggedGroups groups B23 tag23 = -336860396444460336745824 := by decide +kernel

theorem checked23 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 23))) < 0 := by
  change evalPreparedRows rows (matrix 9 1763182667) < 0
  have eq : B23 = matrix 9 1763182667 := paddedMatrix_eq pad23
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B23 tag23 deg23 modelsChecked tagOK23, score23]
  decide +kernel

end DegreeFourStarNinetyOne
