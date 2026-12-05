import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B32 : AdjMatrix 9 := paddedMatrix 9 47279149741366470705694
private def tag32 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad32 : checkPaddedMatrix 9 2697216075 47279149741366470705694 = true := by decide +kernel
private theorem tagOK32 : checkTags B32 models tag32 = true := by decide +kernel
private theorem deg32 : degree B32 0 = 4 := by decide +kernel
private theorem score32 : evalTaggedGroups groups B32 tag32 = -336854120022592119414000 := by decide +kernel

theorem checked32 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 32))) < 0 := by
  change evalPreparedRows rows (matrix 9 2697216075) < 0
  have eq : B32 = matrix 9 2697216075 := paddedMatrix_eq pad32
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B32 tag32 deg32 modelsChecked tagOK32, score32]
  decide +kernel

private def B33 : AdjMatrix 9 := paddedMatrix 9 47279728453918587814430
private def tag33 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad33 : checkPaddedMatrix 9 2698264651 47279728453918587814430 = true := by decide +kernel
private theorem tagOK33 : checkTags B33 models tag33 = true := by decide +kernel
private theorem deg33 : degree B33 0 = 4 := by decide +kernel
private theorem score33 : evalTaggedGroups groups B33 tag33 = -1569490059694364965892016 := by decide +kernel

theorem checked33 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 33))) < 0 := by
  change evalPreparedRows rows (matrix 9 2698264651) < 0
  have eq : B33 = matrix 9 2698264651 := paddedMatrix_eq pad33
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B33 tag33 deg33 modelsChecked tagOK33, score33]
  decide +kernel

end DegreeFourStarNinetyOne
