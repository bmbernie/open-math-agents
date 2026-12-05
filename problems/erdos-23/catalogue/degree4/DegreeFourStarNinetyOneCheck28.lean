import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B56 : AdjMatrix 9 := paddedMatrix 9 66168831355236473324062
private def tag56 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 4, 3]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 4, 3]), (101752, [0, 8, 6, 2, 4, 1, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad56 : checkPaddedMatrix 9 3771336779 66168831355236473324062 = true := by decide +kernel
private theorem tagOK56 : checkTags B56 models tag56 = true := by decide +kernel
private theorem deg56 : degree B56 0 = 4 := by decide +kernel
private theorem score56 : evalTaggedGroups groups B56 tag56 = -2989269331391344984052688 := by decide +kernel

theorem checked56 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 56))) < 0 := by
  change evalPreparedRows rows (matrix 9 3771336779) < 0
  have eq : B56 = matrix 9 3771336779 := paddedMatrix_eq pad56
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B56 tag56 deg56 modelsChecked tagOK56, score56]
  decide +kernel

private def B57 : AdjMatrix 9 := paddedMatrix 9 66168831920385450000926
private def tag57 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 1, 2, 3]), (36216, [0, 5, 7, 1, 2, 4, 3]), (101752, [0, 8, 5, 1, 4, 2, 3]), (36216, [0, 6, 7, 2, 1, 4, 3]), (101752, [0, 8, 6, 2, 4, 1, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad57 : checkPaddedMatrix 9 3771353163 66168831920385450000926 = true := by decide +kernel
private theorem tagOK57 : checkTags B57 models tag57 = true := by decide +kernel
private theorem deg57 : degree B57 0 = 4 := by decide +kernel
private theorem score57 : evalTaggedGroups groups B57 tag57 = -5466681184891652581539888 := by decide +kernel

theorem checked57 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 57))) < 0 := by
  change evalPreparedRows rows (matrix 9 3771353163) < 0
  have eq : B57 = matrix 9 3771353163 := paddedMatrix_eq pad57
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B57 tag57 deg57 modelsChecked tagOK57, score57]
  decide +kernel

end DegreeFourStarNinetyOne
