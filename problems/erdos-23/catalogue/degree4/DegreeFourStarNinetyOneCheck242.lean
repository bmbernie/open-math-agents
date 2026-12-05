import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B484 : AdjMatrix 9 := paddedMatrix 9 937616152529267048448542
private def tag484 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36216, [0, 7, 5, 4, 2, 3, 1]), (36216, [0, 5, 8, 2, 1, 4, 3]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101740, [0, 6, 8, 1, 2, 3, 4]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad484 : checkPaddedMatrix 9 53201358923 937616152529267048448542 = true := by decide +kernel
private theorem tagOK484 : checkTags B484 models tag484 = true := by decide +kernel
private theorem deg484 : degree B484 0 = 4 := by decide +kernel
private theorem score484 : evalTaggedGroups groups B484 tag484 = -32569458389181416402079984 := by decide +kernel

theorem checked484 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 484))) < 0 := by
  change evalPreparedRows rows (matrix 9 53201358923) < 0
  have eq : B484 = matrix 9 53201358923 := paddedMatrix_eq pad484
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B484 tag484 deg484 modelsChecked tagOK484, score484]
  decide +kernel

private def B485 : AdjMatrix 9 := paddedMatrix 9 937911883015080416526878
private def tag485 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 3, 4, 2]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101740, [0, 6, 8, 1, 2, 3, 4]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad485 : checkPaddedMatrix 9 53269497931 937911883015080416526878 = true := by decide +kernel
private theorem tagOK485 : checkTags B485 models tag485 = true := by decide +kernel
private theorem deg485 : degree B485 0 = 4 := by decide +kernel
private theorem score485 : evalTaggedGroups groups B485 tag485 = -18151954464426862536572256 := by decide +kernel

theorem checked485 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 485))) < 0 := by
  change evalPreparedRows rows (matrix 9 53269497931) < 0
  have eq : B485 = matrix 9 53269497931 := paddedMatrix_eq pad485
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B485 tag485 deg485 modelsChecked tagOK485, score485]
  decide +kernel

end DegreeFourStarNinetyOne
