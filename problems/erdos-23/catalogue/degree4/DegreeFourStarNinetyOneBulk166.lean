import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B332 : AdjMatrix 9 := paddedMatrix 9 180116612502248101380638
private def tag332 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad332 : checkPaddedMatrix 9 10352074827 180116612502248101380638 = true := by decide +kernel
private theorem tagOK332 : checkTags B332 models tag332 = true := by decide +kernel
private theorem deg332 : degree B332 0 = 4 := by decide +kernel
private theorem score332 : evalTaggedGroups groups B332 tag332 = -3257097262392667131477648 := by decide +kernel

theorem checked332 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 332))) < 0 := by
  change evalPreparedRows rows (matrix 9 10352074827) < 0
  have eq : B332 = matrix 9 10352074827 := paddedMatrix_eq pad332
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B332 tag332 deg332 modelsChecked tagOK332, score332]
  decide +kernel

private def B333 : AdjMatrix 9 := paddedMatrix 9 180116939008823039263262
private def tag333 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 3, 2, 4]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (34028, [0, 7, 6, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad333 : checkPaddedMatrix 9 10352664651 180116939008823039263262 = true := by decide +kernel
private theorem tagOK333 : checkTags B333 models tag333 = true := by decide +kernel
private theorem deg333 : degree B333 0 = 4 := by decide +kernel
private theorem score333 : evalTaggedGroups groups B333 tag333 = -336861058777624489202208 := by decide +kernel

theorem checked333 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 333))) < 0 := by
  change evalPreparedRows rows (matrix 9 10352664651) < 0
  have eq : B333 = matrix 9 10352664651 := paddedMatrix_eq pad333
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B333 tag333 deg333 modelsChecked tagOK333, score333]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B334 : AdjMatrix 9 := paddedMatrix 9 180116939292492744262174
private def tag334 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 7, 6, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad334 : checkPaddedMatrix 9 10352672843 180116939292492744262174 = true := by decide +kernel
private theorem tagOK334 : checkTags B334 models tag334 = true := by decide +kernel
private theorem deg334 : degree B334 0 = 4 := by decide +kernel
private theorem score334 : evalTaggedGroups groups B334 tag334 = -336855371068048139430912 := by decide +kernel

theorem checked334 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 334))) < 0 := by
  change evalPreparedRows rows (matrix 9 10352672843) < 0
  have eq : B334 = matrix 9 10352672843 := paddedMatrix_eq pad334
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B334 tag334 deg334 modelsChecked tagOK334, score334]
  decide +kernel

private def B335 : AdjMatrix 9 := paddedMatrix 9 180117191214800218489374
private def tag335 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad335 : checkPaddedMatrix 9 10353123403 180117191214800218489374 = true := by decide +kernel
private theorem tagOK335 : checkTags B335 models tag335 = true := by decide +kernel
private theorem deg335 : degree B335 0 = 4 := by decide +kernel
private theorem score335 : evalTaggedGroups groups B335 tag335 = -336858583038222246419376 := by decide +kernel

theorem checked335 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 335))) < 0 := by
  change evalPreparedRows rows (matrix 9 10353123403) < 0
  have eq : B335 = matrix 9 10353123403 := paddedMatrix_eq pad335
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B335 tag335 deg335 modelsChecked tagOK335, score335]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B336 : AdjMatrix 9 := paddedMatrix 9 180411512988719607349790
private def tag336 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 7, 6, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad336 : checkPaddedMatrix 9 10418733131 180411512988719607349790 = true := by decide +kernel
private theorem tagOK336 : checkTags B336 models tag336 = true := by decide +kernel
private theorem deg336 : degree B336 0 = 4 := by decide +kernel
private theorem score336 : evalTaggedGroups groups B336 tag336 = -336864431772474187982112 := by decide +kernel

theorem checked336 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 336))) < 0 := by
  change evalPreparedRows rows (matrix 9 10418733131) < 0
  have eq : B336 = matrix 9 10418733131 := paddedMatrix_eq pad336
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B336 tag336 deg336 modelsChecked tagOK336, score336]
  decide +kernel

private def B337 : AdjMatrix 9 := paddedMatrix 9 198394886200394372284958
private def tag337 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad337 : checkPaddedMatrix 9 11287150667 198394886200394372284958 = true := by decide +kernel
private theorem tagOK337 : checkTags B337 models tag337 = true := by decide +kernel
private theorem deg337 : degree B337 0 = 4 := by decide +kernel
private theorem score337 : evalTaggedGroups groups B337 tag337 = -336861278054532133080912 := by decide +kernel

theorem checked337 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 337))) < 0 := by
  change evalPreparedRows rows (matrix 9 11287150667) < 0
  have eq : B337 = matrix 9 11287150667 := paddedMatrix_eq pad337
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B337 tag337 deg337 modelsChecked tagOK337, score337]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B338 : AdjMatrix 9 := paddedMatrix 9 198395464912946489393694
private def tag338 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad338 : checkPaddedMatrix 9 11288199243 198395464912946489393694 = true := by decide +kernel
private theorem tagOK338 : checkTags B338 models tag338 = true := by decide +kernel
private theorem deg338 : degree B338 0 = 4 := by decide +kernel
private theorem score338 : evalTaggedGroups groups B338 tag338 = -3443052966577453433722752 := by decide +kernel

theorem checked338 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 338))) < 0 := by
  change evalPreparedRows rows (matrix 9 11288199243) < 0
  have eq : B338 = matrix 9 11288199243 := paddedMatrix_eq pad338
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B338 tag338 deg338 modelsChecked tagOK338, score338]
  decide +kernel

private def B339 : AdjMatrix 9 := paddedMatrix 9 198431779688558937702942
private def tag339 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 3, 2]), (33965, [0, 3, 7, 1, 6, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (34227, [0, 1, 3, 7, 8, 2, 4])]
  | _ => []

private theorem pad339 : checkPaddedMatrix 9 11295539275 198431779688558937702942 = true := by decide +kernel
private theorem tagOK339 : checkTags B339 models tag339 = true := by decide +kernel
private theorem deg339 : degree B339 0 = 4 := by decide +kernel
private theorem score339 : evalTaggedGroups groups B339 tag339 = -336858893949160589513616 := by decide +kernel

theorem checked339 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 339))) < 0 := by
  change evalPreparedRows rows (matrix 9 11295539275) < 0
  have eq : B339 = matrix 9 11295539275 := paddedMatrix_eq pad339
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B339 tag339 deg339 modelsChecked tagOK339, score339]
  decide +kernel

end DegreeFourStarNinetyOne
