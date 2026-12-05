import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B52 : AdjMatrix 9 := paddedMatrix 9 66168543331572802585118
private def tag52 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 5, 6, 1, 4]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 1, 6, 3, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad52 : checkPaddedMatrix 9 3770818635 66168543331572802585118 = true := by decide +kernel
private theorem tagOK52 : checkTags B52 models tag52 = true := by decide +kernel
private theorem deg52 : degree B52 0 = 4 := by decide +kernel
private theorem score52 : evalTaggedGroups groups B52 tag52 = -2542799438600471351067024 := by decide +kernel

theorem checked52 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 52))) < 0 := by
  change evalPreparedRows rows (matrix 9 3770818635) < 0
  have eq : B52 = matrix 9 3770818635 := paddedMatrix_eq pad52
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B52 tag52 deg52 modelsChecked tagOK52, score52]
  decide +kernel

private def B53 : AdjMatrix 9 := paddedMatrix 9 66168615389175413670430
private def tag53 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 3, 6, 1, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad53 : checkPaddedMatrix 9 3770949707 66168615389175413670430 = true := by decide +kernel
private theorem tagOK53 : checkTags B53 models tag53 = true := by decide +kernel
private theorem deg53 : degree B53 0 = 4 := by decide +kernel
private theorem score53 : evalTaggedGroups groups B53 tag53 = -783416404677865123692576 := by decide +kernel

theorem checked53 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 53))) < 0 := by
  change evalPreparedRows rows (matrix 9 3770949707) < 0
  have eq : B53 = matrix 9 3770949707 := paddedMatrix_eq pad53
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B53 tag53 deg53 modelsChecked tagOK53, score53]
  decide +kernel

end DegreeFourStarNinetyOne
