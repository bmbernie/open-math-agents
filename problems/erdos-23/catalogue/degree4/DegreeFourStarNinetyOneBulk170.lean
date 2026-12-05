import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B340 : AdjMatrix 9 := paddedMatrix 9 198432358401111054811678
private def tag340 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 3, 2]), (33965, [0, 3, 7, 1, 6, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (34227, [0, 1, 3, 7, 8, 2, 4])]
  | _ => []

private theorem pad340 : checkPaddedMatrix 9 11296587851 198432358401111054811678 = true := by decide +kernel
private theorem tagOK340 : checkTags B340 models tag340 = true := by decide +kernel
private theorem deg340 : degree B340 0 = 4 := by decide +kernel
private theorem score340 : evalTaggedGroups groups B340 tag340 = -336859905388575177480384 := by decide +kernel

theorem checked340 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 340))) < 0 := by
  change evalPreparedRows rows (matrix 9 11296587851) < 0
  have eq : B340 = matrix 9 11296587851 := paddedMatrix_eq pad340
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B340 tag340 deg340 modelsChecked tagOK340, score340]
  decide +kernel

private def B341 : AdjMatrix 9 := paddedMatrix 9 198450226432632680743454
private def tag341 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 2, 3, 1]), (36076, [0, 8, 5, 4, 1, 3, 2]), (33965, [0, 3, 7, 2, 6, 1, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 7, 8, 3, 1, 2, 4])]
  | _ => []

private theorem pad341 : checkPaddedMatrix 9 11299733579 198450226432632680743454 = true := by decide +kernel
private theorem tagOK341 : checkTags B341 models tag341 = true := by decide +kernel
private theorem deg341 : degree B341 0 = 4 := by decide +kernel
private theorem score341 : evalTaggedGroups groups B341 tag341 = -336860046516720892267872 := by decide +kernel

theorem checked341 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 341))) < 0 := by
  change evalPreparedRows rows (matrix 9 11299733579) < 0
  have eq : B341 = matrix 9 11299733579 := paddedMatrix_eq pad341
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B341 tag341 deg341 modelsChecked tagOK341, score341]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B342 : AdjMatrix 9 := paddedMatrix 9 198450805145184797852190
private def tag342 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 2, 3, 1]), (36076, [0, 8, 5, 4, 1, 3, 2]), (33965, [0, 3, 7, 2, 6, 1, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 7, 8, 3, 1, 2, 4])]
  | _ => []

private theorem pad342 : checkPaddedMatrix 9 11300782155 198450805145184797852190 = true := by decide +kernel
private theorem tagOK342 : checkTags B342 models tag342 = true := by decide +kernel
private theorem deg342 : degree B342 0 = 4 := by decide +kernel
private theorem score342 : evalTaggedGroups groups B342 tag342 = -336859445959281198892944 := by decide +kernel

theorem checked342 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 342))) < 0 := by
  change evalPreparedRows rows (matrix 9 11300782155) < 0
  have eq : B342 = matrix 9 11300782155 := paddedMatrix_eq pad342
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B342 tag342 deg342 modelsChecked tagOK342, score342]
  decide +kernel

private def B343 : AdjMatrix 9 := paddedMatrix 9 198505566673632689062430
private def tag343 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 4, 2]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 7, 8, 1, 3, 4, 2])]
  | _ => []

private theorem pad343 : checkPaddedMatrix 9 11312316491 198505566673632689062430 = true := by decide +kernel
private theorem tagOK343 : checkTags B343 models tag343 = true := by decide +kernel
private theorem deg343 : degree B343 0 = 4 := by decide +kernel
private theorem score343 : evalTaggedGroups groups B343 tag343 = -336845995041975154078896 := by decide +kernel

theorem checked343 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 343))) < 0 := by
  change evalPreparedRows rows (matrix 9 11312316491) < 0
  have eq : B343 = matrix 9 11312316491 := paddedMatrix_eq pad343
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B343 tag343 deg343 modelsChecked tagOK343, score343]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B344 : AdjMatrix 9 := paddedMatrix 9 198506145386184806171166
private def tag344 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 4, 2]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 7, 8, 1, 3, 4, 2])]
  | _ => []

private theorem pad344 : checkPaddedMatrix 9 11313365067 198506145386184806171166 = true := by decide +kernel
private theorem tagOK344 : checkTags B344 models tag344 = true := by decide +kernel
private theorem deg344 : degree B344 0 = 4 := by decide +kernel
private theorem score344 : evalTaggedGroups groups B344 tag344 = -336844421893246082587776 := by decide +kernel

theorem checked344 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 344))) < 0 := by
  change evalPreparedRows rows (matrix 9 11313365067) < 0
  have eq : B344 = matrix 9 11313365067 := paddedMatrix_eq pad344
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B344 tag344 deg344 modelsChecked tagOK344, score344]
  decide +kernel

private def B345 : AdjMatrix 9 := paddedMatrix 9 198560906905870997520926
private def tag345 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 3, 5, 1, 2]), (36076, [0, 8, 5, 4, 1, 3, 2]), (33965, [0, 3, 7, 4, 6, 1, 2]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 7, 8, 3, 1, 4, 2])]
  | _ => []

private theorem pad345 : checkPaddedMatrix 9 11324899403 198560906905870997520926 = true := by decide +kernel
private theorem tagOK345 : checkTags B345 models tag345 = true := by decide +kernel
private theorem deg345 : degree B345 0 = 4 := by decide +kernel
private theorem score345 : evalTaggedGroups groups B345 tag345 = -336854534312779374832704 := by decide +kernel

theorem checked345 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 345))) < 0 := by
  change evalPreparedRows rows (matrix 9 11324899403) < 0
  have eq : B345 = matrix 9 11324899403 := paddedMatrix_eq pad345
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B345 tag345 deg345 modelsChecked tagOK345, score345]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B346 : AdjMatrix 9 := paddedMatrix 9 198561485618423114629662
private def tag346 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 3, 5, 1, 2]), (36076, [0, 8, 5, 4, 1, 3, 2]), (33965, [0, 3, 7, 4, 6, 1, 2]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 7, 8, 3, 1, 4, 2])]
  | _ => []

private theorem pad346 : checkPaddedMatrix 9 11325947979 198561485618423114629662 = true := by decide +kernel
private theorem tagOK346 : checkTags B346 models tag346 = true := by decide +kernel
private theorem deg346 : degree B346 0 = 4 := by decide +kernel
private theorem score346 : evalTaggedGroups groups B346 tag346 = -336858346371706272510624 := by decide +kernel

theorem checked346 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 346))) < 0 := by
  change evalPreparedRows rows (matrix 9 11325947979) < 0
  have eq : B346 = matrix 9 11325947979 := paddedMatrix_eq pad346
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B346 tag346 deg346 modelsChecked tagOK346, score346]
  decide +kernel

private def B347 : AdjMatrix 9 := paddedMatrix 9 198690038609173352481310
private def tag347 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36076, [0, 7, 5, 4, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad347 : checkPaddedMatrix 9 11354259531 198690038609173352481310 = true := by decide +kernel
private theorem tagOK347 : checkTags B347 models tag347 = true := by decide +kernel
private theorem deg347 : degree B347 0 = 4 := by decide +kernel
private theorem score347 : evalTaggedGroups groups B347 tag347 = -336862979940076609742640 := by decide +kernel

theorem checked347 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 347))) < 0 := by
  change evalPreparedRows rows (matrix 9 11354259531) < 0
  have eq : B347 = matrix 9 11354259531 := paddedMatrix_eq pad347
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B347 tag347 deg347 modelsChecked tagOK347, score347]
  decide +kernel

end DegreeFourStarNinetyOne
