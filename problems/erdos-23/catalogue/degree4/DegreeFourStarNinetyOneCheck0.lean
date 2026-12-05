import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B0 : AdjMatrix 9 := paddedMatrix 9 28352717839692053545502
private def tag0 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (33955, [0, 1, 2, 5, 7, 3, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33955, [0, 1, 2, 6, 7, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad0 : checkPaddedMatrix 9 1614942283 28352717839692053545502 = true := by decide +kernel
private theorem tagOK0 : checkTags B0 models tag0 = true := by decide +kernel
private theorem deg0 : degree B0 0 = 4 := by decide +kernel
private theorem score0 : evalTaggedGroups groups B0 tag0 = -336843057886832931754752 := by decide +kernel

theorem checked0 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 0))) < 0 := by
  change evalPreparedRows rows (matrix 9 1614942283) < 0
  have eq : B0 = matrix 9 1614942283 := paddedMatrix_eq pad0
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B0 tag0 deg0 modelsChecked tagOK0, score0]
  decide +kernel

private def B1 : AdjMatrix 9 := paddedMatrix 9 28371164583765796586014
private def tag1 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (33877, [0, 2, 5, 7, 1, 3, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33877, [0, 2, 6, 7, 1, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 2, 8, 1, 7, 3, 4])]
  | _ => []

private theorem pad1 : checkPaddedMatrix 9 1619136587 28371164583765796586014 = true := by decide +kernel
private theorem tagOK1 : checkTags B1 models tag1 = true := by decide +kernel
private theorem deg1 : degree B1 0 = 4 := by decide +kernel
private theorem score1 : evalTaggedGroups groups B1 tag1 = -336841821964966884264000 := by decide +kernel

theorem checked1 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 1))) < 0 := by
  change evalPreparedRows rows (matrix 9 1619136587) < 0
  have eq : B1 = matrix 9 1619136587 := paddedMatrix_eq pad1
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B1 tag1 deg1 modelsChecked tagOK1, score1]
  decide +kernel

end DegreeFourStarNinetyOne
