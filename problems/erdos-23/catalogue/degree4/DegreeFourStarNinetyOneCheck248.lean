import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B496 : AdjMatrix 9 := paddedMatrix 9 1088584170770975018058270
private def tag496 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36076, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad496 : checkPaddedMatrix 9 61757472843 1088584170770975018058270 = true := by decide +kernel
private theorem tagOK496 : checkTags B496 models tag496 = true := by decide +kernel
private theorem deg496 : degree B496 0 = 4 := by decide +kernel
private theorem score496 : evalTaggedGroups groups B496 tag496 = -336865737081696026204016 := by decide +kernel

theorem checked496 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 496))) < 0 := by
  change evalPreparedRows rows (matrix 9 61757472843) < 0
  have eq : B496 = matrix 9 61757472843 := paddedMatrix_eq pad496
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B496 tag496 deg496 modelsChecked tagOK496, score496]
  decide +kernel

private def B497 : AdjMatrix 9 := paddedMatrix 9 1088657957756048769417758
private def tag497 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36076, [0, 8, 7, 4, 1, 2, 3])]
  | _ => []

private theorem pad497 : checkPaddedMatrix 9 61774250059 1088657957756048769417758 = true := by decide +kernel
private theorem tagOK497 : checkTags B497 models tag497 = true := by decide +kernel
private theorem deg497 : degree B497 0 = 4 := by decide +kernel
private theorem score497 : evalTaggedGroups groups B497 tag497 = -336869353108478797917840 := by decide +kernel

theorem checked497 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 497))) < 0 := by
  change evalPreparedRows rows (matrix 9 61774250059) < 0
  have eq : B497 = matrix 9 61774250059 := paddedMatrix_eq pad497
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B497 tag497 deg497 modelsChecked tagOK497, score497]
  decide +kernel

end DegreeFourStarNinetyOne
