import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B16 : AdjMatrix 9 := paddedMatrix 9 28703753164464423600670
private def tag16 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 2, 3, 4]), (34028, [0, 7, 5, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad16 : checkPaddedMatrix 9 1695617099 28703753164464423600670 = true := by decide +kernel
private theorem tagOK16 : checkTags B16 models tag16 = true := by decide +kernel
private theorem deg16 : degree B16 0 = 4 := by decide +kernel
private theorem score16 : evalTaggedGroups groups B16 tag16 = -336847090378032653313456 := by decide +kernel

theorem checked16 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 16))) < 0 := by
  change evalPreparedRows rows (matrix 9 1695617099) < 0
  have eq : B16 = matrix 9 1695617099 := paddedMatrix_eq pad16
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B16 tag16 deg16 modelsChecked tagOK16, score16]
  decide +kernel

private def B17 : AdjMatrix 9 := paddedMatrix 9 28777648165569069203998
private def tag17 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 3, 2, 4]), (34028, [0, 7, 5, 1, 4, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad17 : checkPaddedMatrix 9 1712588875 28777648165569069203998 = true := by decide +kernel
private theorem tagOK17 : checkTags B17 models tag17 = true := by decide +kernel
private theorem deg17 : degree B17 0 = 4 := by decide +kernel
private theorem score17 : evalTaggedGroups groups B17 tag17 = -336841550425384299559008 := by decide +kernel

theorem checked17 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 17))) < 0 := by
  change evalPreparedRows rows (matrix 9 1712588875) < 0
  have eq : B17 = matrix 9 1712588875 := paddedMatrix_eq pad17
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B17 tag17 deg17 modelsChecked tagOK17, score17]
  decide +kernel

end DegreeFourStarNinetyOne
