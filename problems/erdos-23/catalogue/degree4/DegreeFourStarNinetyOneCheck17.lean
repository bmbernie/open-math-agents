import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B34 : AdjMatrix 9 := paddedMatrix 9 47279800016732410036766
private def tag34 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 2, 5, 3, 4]), (33965, [0, 1, 8, 3, 5, 2, 4]), (36216, [0, 6, 7, 2, 1, 3, 4]), (36216, [0, 6, 8, 3, 1, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad34 : checkPaddedMatrix 9 2698381387 47279800016732410036766 = true := by decide +kernel
private theorem tagOK34 : checkTags B34 models tag34 = true := by decide +kernel
private theorem deg34 : degree B34 0 = 4 := by decide +kernel
private theorem score34 : evalTaggedGroups groups B34 tag34 = -336857862615642178643376 := by decide +kernel

theorem checked34 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 34))) < 0 := by
  change evalPreparedRows rows (matrix 9 2698381387) < 0
  have eq : B34 = matrix 9 2698381387 := paddedMatrix_eq pad34
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B34 tag34 deg34 modelsChecked tagOK34, score34]
  decide +kernel

private def B35 : AdjMatrix 9 := paddedMatrix 9 47316693504896975454750
private def tag35 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (33965, [0, 1, 8, 3, 5, 2, 4]), (36216, [0, 6, 7, 3, 1, 2, 4]), (36216, [0, 6, 8, 3, 1, 2, 4]), (34227, [0, 1, 3, 7, 8, 2, 4])]
  | _ => []

private theorem pad35 : checkPaddedMatrix 9 2706769995 47316693504896975454750 = true := by decide +kernel
private theorem tagOK35 : checkTags B35 models tag35 = true := by decide +kernel
private theorem deg35 : degree B35 0 = 4 := by decide +kernel
private theorem score35 : evalTaggedGroups groups B35 tag35 = -336853329136169522531904 := by decide +kernel

theorem checked35 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 35))) < 0 := by
  change evalPreparedRows rows (matrix 9 2706769995) < 0
  have eq : B35 = matrix 9 2706769995 := paddedMatrix_eq pad35
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B35 tag35 deg35 modelsChecked tagOK35, score35]
  decide +kernel

end DegreeFourStarNinetyOne
