import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B46 : AdjMatrix 9 := paddedMatrix 9 57075169743066588529182
private def tag46 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 2, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 3, 4, 1]), (36216, [0, 6, 8, 2, 3, 4, 1]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad46 : checkPaddedMatrix 9 3315206219 57075169743066588529182 = true := by decide +kernel
private theorem tagOK46 : checkTags B46 models tag46 = true := by decide +kernel
private theorem deg46 : degree B46 0 = 4 := by decide +kernel
private theorem score46 : evalTaggedGroups groups B46 tag46 = -336856125528404716849344 := by decide +kernel

theorem checked46 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 46))) < 0 := by
  change evalPreparedRows rows (matrix 9 3315206219) < 0
  have eq : B46 = matrix 9 3315206219 := paddedMatrix_eq pad46
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B46 tag46 deg46 modelsChecked tagOK46, score46]
  decide +kernel

private def B47 : AdjMatrix 9 := paddedMatrix 9 57185850216304905306654
private def tag47 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 4, 2, 3, 1]), (36216, [0, 6, 8, 2, 3, 4, 1]), (36216, [0, 7, 8, 3, 2, 4, 1])]
  | _ => []

private theorem pad47 : checkPaddedMatrix 9 3340372043 57185850216304905306654 = true := by decide +kernel
private theorem tagOK47 : checkTags B47 models tag47 = true := by decide +kernel
private theorem deg47 : degree B47 0 = 4 := by decide +kernel
private theorem score47 : evalTaggedGroups groups B47 tag47 = -336856188409905023842464 := by decide +kernel

theorem checked47 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 47))) < 0 := by
  change evalPreparedRows rows (matrix 9 3340372043) < 0
  have eq : B47 = matrix 9 3340372043 := paddedMatrix_eq pad47
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B47 tag47 deg47 modelsChecked tagOK47, score47]
  decide +kernel

end DegreeFourStarNinetyOne
