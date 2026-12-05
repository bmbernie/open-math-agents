import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B20 : AdjMatrix 9 := paddedMatrix 9 28814757830888108999198
private def tag20 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 2, 4, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34227, [0, 2, 4, 6, 7, 1, 3]), (36216, [0, 6, 8, 2, 1, 4, 3]), (36216, [0, 7, 8, 2, 1, 4, 3])]
  | _ => []

private theorem pad20 : checkPaddedMatrix 9 1721370699 28814757830888108999198 = true := by decide +kernel
private theorem tagOK20 : checkTags B20 models tag20 = true := by decide +kernel
private theorem deg20 : degree B20 0 = 4 := by decide +kernel
private theorem score20 : evalTaggedGroups groups B20 tag20 = -336858440186854552486176 := by decide +kernel

theorem checked20 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 20))) < 0 := by
  change evalPreparedRows rows (matrix 9 1721370699) < 0
  have eq : B20 = matrix 9 1721370699 := paddedMatrix_eq pad20
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B20 tag20 deg20 modelsChecked tagOK20, score20]
  decide +kernel

private def B21 : AdjMatrix 9 := paddedMatrix 9 28945319493059972891166
private def tag21 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (33955, [0, 1, 2, 5, 7, 3, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (34028, [0, 6, 7, 1, 2, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad21 : checkPaddedMatrix 9 1749160011 28945319493059972891166 = true := by decide +kernel
private theorem tagOK21 : checkTags B21 models tag21 = true := by decide +kernel
private theorem deg21 : degree B21 0 = 4 := by decide +kernel
private theorem score21 : evalTaggedGroups groups B21 tag21 = -336848191567116174291312 := by decide +kernel

theorem checked21 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 21))) < 0 := by
  change evalPreparedRows rows (matrix 9 1749160011) < 0
  have eq : B21 = matrix 9 1749160011 := paddedMatrix_eq pad21
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B21 tag21 deg21 modelsChecked tagOK21, score21]
  decide +kernel

end DegreeFourStarNinetyOne
