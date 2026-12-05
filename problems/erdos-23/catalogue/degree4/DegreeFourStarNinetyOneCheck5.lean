import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B10 : AdjMatrix 9 := paddedMatrix 9 28481917044237971898910
private def tag10 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 6, 5, 2, 4]), (33955, [0, 1, 4, 7, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad10 : checkPaddedMatrix 9 1644431435 28481917044237971898910 = true := by decide +kernel
private theorem tagOK10 : checkTags B10 models tag10 = true := by decide +kernel
private theorem deg10 : degree B10 0 = 4 := by decide +kernel
private theorem score10 : evalTaggedGroups groups B10 tag10 = -336851674596401375513088 := by decide +kernel

theorem checked10 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 10))) < 0 := by
  change evalPreparedRows rows (matrix 9 1644431435) < 0
  have eq : B10 = matrix 9 1644431435 := paddedMatrix_eq pad10
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B10 tag10 deg10 modelsChecked tagOK10, score10]
  decide +kernel

private def B11 : AdjMatrix 9 := paddedMatrix 9 28482061163815504331294
private def tag11 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 6, 5, 2, 3]), (33955, [0, 1, 4, 7, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad11 : checkPaddedMatrix 9 1644693579 28482061163815504331294 = true := by decide +kernel
private theorem tagOK11 : checkTags B11 models tag11 = true := by decide +kernel
private theorem deg11 : degree B11 0 = 4 := by decide +kernel
private theorem score11 : evalTaggedGroups groups B11 tag11 = -336850366130167320284688 := by decide +kernel

theorem checked11 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 11))) < 0 := by
  change evalPreparedRows rows (matrix 9 1644693579) < 0
  have eq : B11 = matrix 9 1644693579 := paddedMatrix_eq pad11
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B11 tag11 deg11 modelsChecked tagOK11, score11]
  decide +kernel

end DegreeFourStarNinetyOne
