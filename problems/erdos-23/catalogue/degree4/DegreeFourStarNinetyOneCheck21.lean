import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B42 : AdjMatrix 9 := paddedMatrix 9 56779367058921669001758
private def tag42 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 2, 3, 1]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36066, [0, 7, 4, 6, 2, 3, 1]), (36066, [0, 8, 4, 6, 2, 3, 1]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad42 : checkPaddedMatrix 9 3246932043 56779367058921669001758 = true := by decide +kernel
private theorem tagOK42 : checkTags B42 models tag42 = true := by decide +kernel
private theorem deg42 : degree B42 0 = 4 := by decide +kernel
private theorem score42 : evalTaggedGroups groups B42 tag42 = -15091107354088716935606976 := by decide +kernel

theorem checked42 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 42))) < 0 := by
  change evalPreparedRows rows (matrix 9 3246932043) < 0
  have eq : B42 = matrix 9 3246932043 := paddedMatrix_eq pad42
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B42 tag42 deg42 modelsChecked tagOK42, score42]
  decide +kernel

private def B43 : AdjMatrix 9 := paddedMatrix 9 56779873214710075900446
private def tag43 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (34227, [0, 2, 3, 6, 8, 1, 4]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad43 : checkPaddedMatrix 9 3247835211 56779873214710075900446 = true := by decide +kernel
private theorem tagOK43 : checkTags B43 models tag43 = true := by decide +kernel
private theorem deg43 : degree B43 0 = 4 := by decide +kernel
private theorem score43 : evalTaggedGroups groups B43 tag43 = -781416771966492527171952 := by decide +kernel

theorem checked43 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 43))) < 0 := by
  change evalPreparedRows rows (matrix 9 3247835211) < 0
  have eq : B43 = matrix 9 3247835211 := paddedMatrix_eq pad43
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B43 tag43 deg43 modelsChecked tagOK43, score43]
  decide +kernel

end DegreeFourStarNinetyOne
