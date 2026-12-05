import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B54 : AdjMatrix 9 := paddedMatrix 9 66168795326439437615646
private def tag54 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad54 : checkPaddedMatrix 9 3771271243 66168795326439437615646 = true := by decide +kernel
private theorem tagOK54 : checkTags B54 models tag54 = true := by decide +kernel
private theorem deg54 : degree B54 0 = 4 := by decide +kernel
private theorem score54 : evalTaggedGroups groups B54 tag54 = -2110869306192591210688704 := by decide +kernel

theorem checked54 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 54))) < 0 := by
  change evalPreparedRows rows (matrix 9 3771271243) < 0
  have eq : B54 = matrix 9 3771271243 := paddedMatrix_eq pad54
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B54 tag54 deg54 modelsChecked tagOK54, score54]
  decide +kernel

private def B55 : AdjMatrix 9 := paddedMatrix 9 66168795537549965099550
private def tag55 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 4, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad55 : checkPaddedMatrix 9 3771277387 66168795537549965099550 = true := by decide +kernel
private theorem tagOK55 : checkTags B55 models tag55 = true := by decide +kernel
private theorem deg55 : degree B55 0 = 4 := by decide +kernel
private theorem score55 : evalTaggedGroups groups B55 tag55 = -4033556514133261963439040 := by decide +kernel

theorem checked55 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 55))) < 0 := by
  change evalPreparedRows rows (matrix 9 3771277387) < 0
  have eq : B55 = matrix 9 3771277387 := paddedMatrix_eq pad55
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B55 tag55 deg55 modelsChecked tagOK55, score55]
  decide +kernel

end DegreeFourStarNinetyOne
