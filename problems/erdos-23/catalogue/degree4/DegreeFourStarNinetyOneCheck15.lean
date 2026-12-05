import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B30 : AdjMatrix 9 := paddedMatrix 9 37816114151131002962462
private def tag30 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 2, 7, 1, 3, 4]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 2, 4, 5, 7, 1, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33955, [0, 2, 4, 6, 7, 1, 3]), (33955, [0, 3, 4, 6, 8, 1, 2]), (33955, [0, 2, 3, 8, 7, 1, 4])]
  | _ => []

private theorem pad30 : checkPaddedMatrix 9 2156413003 37816114151131002962462 = true := by decide +kernel
private theorem tagOK30 : checkTags B30 models tag30 = true := by decide +kernel
private theorem deg30 : degree B30 0 = 4 := by decide +kernel
private theorem score30 : evalTaggedGroups groups B30 tag30 = -336844052356330413473472 := by decide +kernel

theorem checked30 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 30))) < 0 := by
  change evalPreparedRows rows (matrix 9 2156413003) < 0
  have eq : B30 = matrix 9 2156413003 := paddedMatrix_eq pad30
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B30 tag30 deg30 modelsChecked tagOK30, score30]
  decide +kernel

private def B31 : AdjMatrix 9 := paddedMatrix 9 37926794624369319739934
private def tag31 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33877, [0, 4, 6, 7, 1, 2, 3]), (33955, [0, 3, 4, 6, 8, 1, 2]), (33955, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad31 : checkPaddedMatrix 9 2181578827 37926794624369319739934 = true := by decide +kernel
private theorem tagOK31 : checkTags B31 models tag31 = true := by decide +kernel
private theorem deg31 : degree B31 0 = 4 := by decide +kernel
private theorem score31 : evalTaggedGroups groups B31 tag31 = -336842431532018922303072 := by decide +kernel

theorem checked31 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 31))) < 0 := by
  change evalPreparedRows rows (matrix 9 2181578827) < 0
  have eq : B31 = matrix 9 2181578827 := paddedMatrix_eq pad31
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B31 tag31 deg31 modelsChecked tagOK31, score31]
  decide +kernel

end DegreeFourStarNinetyOne
