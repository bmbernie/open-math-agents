import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B64 : AdjMatrix 9 := paddedMatrix 9 66186989864553130902046
private def tag64 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (33955, [0, 2, 3, 7, 6, 1, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad64 : checkPaddedMatrix 9 3775006795 66186989864553130902046 = true := by decide +kernel
private theorem tagOK64 : checkTags B64 models tag64 = true := by decide +kernel
private theorem deg64 : degree B64 0 = 4 := by decide +kernel
private theorem score64 : evalTaggedGroups groups B64 tag64 = -4026939614099936962787952 := by decide +kernel

theorem checked64 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 64))) < 0 := by
  change evalPreparedRows rows (matrix 9 3775006795) < 0
  have eq : B64 = matrix 9 3775006795 := paddedMatrix_eq pad64
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B64 tag64 deg64 modelsChecked tagOK64, score64]
  decide +kernel

private def B65 : AdjMatrix 9 := paddedMatrix 9 66187062133266269471262
private def tag65 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad65 : checkPaddedMatrix 9 3775144011 66187062133266269471262 = true := by decide +kernel
private theorem tagOK65 : checkTags B65 models tag65 = true := by decide +kernel
private theorem deg65 : degree B65 0 = 4 := by decide +kernel
private theorem score65 : evalTaggedGroups groups B65 tag65 = -5818578366700558536509088 := by decide +kernel

theorem checked65 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 65))) < 0 := by
  change evalPreparedRows rows (matrix 9 3775144011) < 0
  have eq : B65 = matrix 9 3775144011 := paddedMatrix_eq pad65
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B65 tag65 deg65 modelsChecked tagOK65, score65]
  decide +kernel

end DegreeFourStarNinetyOne
