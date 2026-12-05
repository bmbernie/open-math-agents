import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B24 : AdjMatrix 9 := paddedMatrix 9 29074518697605891244574
private def tag24 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 6, 5, 2, 4]), (33955, [0, 1, 4, 7, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34028, [0, 7, 6, 3, 4, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad24 : checkPaddedMatrix 9 1778649163 29074518697605891244574 = true := by decide +kernel
private theorem tagOK24 : checkTags B24 models tag24 = true := by decide +kernel
private theorem deg24 : degree B24 0 = 4 := by decide +kernel
private theorem score24 : evalTaggedGroups groups B24 tag24 = -336864317258918044902816 := by decide +kernel

theorem checked24 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 24))) < 0 := by
  change evalPreparedRows rows (matrix 9 1778649163) < 0
  have eq : B24 = matrix 9 1778649163 := paddedMatrix_eq pad24
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B24 tag24 deg24 modelsChecked tagOK24, score24]
  decide +kernel

private def B25 : AdjMatrix 9 := paddedMatrix 9 29093616211825772675614
private def tag25 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 4, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (101740, [0, 6, 7, 1, 4, 2, 3]), (36216, [0, 6, 8, 2, 1, 3, 4]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad25 : checkPaddedMatrix 9 1784023115 29093616211825772675614 = true := by decide +kernel
private theorem tagOK25 : checkTags B25 models tag25 = true := by decide +kernel
private theorem deg25 : degree B25 0 = 4 := by decide +kernel
private theorem score25 : evalTaggedGroups groups B25 tag25 = -2295882927401570748195624 := by decide +kernel

theorem checked25 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 25))) < 0 := by
  change evalPreparedRows rows (matrix 9 1784023115) < 0
  have eq : B25 = matrix 9 1784023115 := paddedMatrix_eq pad25
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B25 tag25 deg25 modelsChecked tagOK25, score25]
  decide +kernel

end DegreeFourStarNinetyOne
