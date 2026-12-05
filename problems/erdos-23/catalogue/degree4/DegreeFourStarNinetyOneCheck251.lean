import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B502 : AdjMatrix 9 := paddedMatrix 9 1126436889619040290865694
private def tag502 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33877, [0, 4, 6, 7, 1, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (101612, [0, 8, 7, 4, 1, 2, 3])]
  | _ => []

private theorem pad502 : checkPaddedMatrix 9 63921733707 1126436889619040290865694 = true := by decide +kernel
private theorem tagOK502 : checkTags B502 models tag502 = true := by decide +kernel
private theorem deg502 : degree B502 0 = 4 := by decide +kernel
private theorem score502 : evalTaggedGroups groups B502 tag502 = -35650313095544065523333088 := by decide +kernel

theorem checked502 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 502))) < 0 := by
  change evalPreparedRows rows (matrix 9 63921733707) < 0
  have eq : B502 = matrix 9 63921733707 := paddedMatrix_eq pad502
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B502 tag502 deg502 modelsChecked tagOK502, score502]
  decide +kernel

end DegreeFourStarNinetyOne
