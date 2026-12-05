import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B284 : AdjMatrix 9 := paddedMatrix 9 142188446925550705328670
private def tag284 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 3, 4, 2]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101880, [0, 8, 6, 2, 4, 1, 3]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad284 : checkPaddedMatrix 9 8172210251 142188446925550705328670 = true := by decide +kernel
private theorem tagOK284 : checkTags B284 models tag284 = true := by decide +kernel
private theorem deg284 : degree B284 0 = 4 := by decide +kernel
private theorem score284 : evalTaggedGroups groups B284 tag284 = -336858137604036056903904 := by decide +kernel

theorem checked284 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 284))) < 0 := by
  change evalPreparedRows rows (matrix 9 8172210251) < 0
  have eq : B284 = matrix 9 8172210251 := paddedMatrix_eq pad284
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B284 tag284 deg284 modelsChecked tagOK284, score284]
  decide +kernel

private def B285 : AdjMatrix 9 := paddedMatrix 9 142188518983153316413982
private def tag285 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 3, 4, 2]), (101606, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad285 : checkPaddedMatrix 9 8172341323 142188518983153316413982 = true := by decide +kernel
private theorem tagOK285 : checkTags B285 models tag285 = true := by decide +kernel
private theorem deg285 : degree B285 0 = 4 := by decide +kernel
private theorem score285 : evalTaggedGroups groups B285 tag285 = -336858883305729705434448 := by decide +kernel

theorem checked285 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 285))) < 0 := by
  change evalPreparedRows rows (matrix 9 8172341323) < 0
  have eq : B285 = matrix 9 8172341323 := paddedMatrix_eq pad285
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B285 tag285 deg285 modelsChecked tagOK285, score285]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B286 : AdjMatrix 9 := paddedMatrix 9 142224509495168861651486
private def tag286 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (101752, [0, 7, 6, 2, 1, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad286 : checkPaddedMatrix 9 8179091531 142224509495168861651486 = true := by decide +kernel
private theorem tagOK286 : checkTags B286 models tag286 = true := by decide +kernel
private theorem deg286 : degree B286 0 = 4 := by decide +kernel
private theorem score286 : evalTaggedGroups groups B286 tag286 = -7318215196763083222498560 := by decide +kernel

theorem checked286 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 286))) < 0 := by
  change evalPreparedRows rows (matrix 9 8179091531) < 0
  have eq : B286 = matrix 9 8179091531 := paddedMatrix_eq pad286
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B286 tag286 deg286 modelsChecked tagOK286, score286]
  decide +kernel

private def B287 : AdjMatrix 9 := paddedMatrix 9 142224617581568508445214
private def tag287 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36344, [0, 7, 6, 2, 3, 4, 1]), (101880, [0, 8, 6, 2, 3, 1, 4]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad287 : checkPaddedMatrix 9 8179288139 142224617581568508445214 = true := by decide +kernel
private theorem tagOK287 : checkTags B287 models tag287 = true := by decide +kernel
private theorem deg287 : degree B287 0 = 4 := by decide +kernel
private theorem score287 : evalTaggedGroups groups B287 tag287 = -336853151482066980703776 := by decide +kernel

theorem checked287 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 287))) < 0 := by
  change evalPreparedRows rows (matrix 9 8179288139) < 0
  have eq : B287 = matrix 9 8179288139 := paddedMatrix_eq pad287
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B287 tag287 deg287 modelsChecked tagOK287, score287]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B288 : AdjMatrix 9 := paddedMatrix 9 142225196294120625553950
private def tag288 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36344, [0, 7, 6, 2, 3, 4, 1]), (101880, [0, 8, 6, 2, 3, 1, 4]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad288 : checkPaddedMatrix 9 8180336715 142225196294120625553950 = true := by decide +kernel
private theorem tagOK288 : checkTags B288 models tag288 = true := by decide +kernel
private theorem deg288 : degree B288 0 = 4 := by decide +kernel
private theorem score288 : evalTaggedGroups groups B288 tag288 = -15017776943791800274971408 := by decide +kernel

theorem checked288 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 288))) < 0 := by
  change evalPreparedRows rows (matrix 9 8180336715) < 0
  have eq : B288 = matrix 9 8180336715 := paddedMatrix_eq pad288
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B288 tag288 deg288 modelsChecked tagOK288, score288]
  decide +kernel

private def B289 : AdjMatrix 9 := paddedMatrix 9 142225484528894823776798
private def tag289 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101612, [0, 6, 5, 1, 2, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (473163, [0, 2, 3, 4, 1, 6, 7]), (105976, [0, 8, 6, 2, 3, 4, 1]), (105976, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad289 : checkPaddedMatrix 9 8180861003 142225484528894823776798 = true := by decide +kernel
private theorem tagOK289 : checkTags B289 models tag289 = true := by decide +kernel
private theorem deg289 : degree B289 0 = 4 := by decide +kernel
private theorem score289 : evalTaggedGroups groups B289 tag289 = -21348785536999870523190912 := by decide +kernel

theorem checked289 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 289))) < 0 := by
  change evalPreparedRows rows (matrix 9 8180861003) < 0
  have eq : B289 = matrix 9 8180861003 := paddedMatrix_eq pad289
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B289 tag289 deg289 modelsChecked tagOK289, score289]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B290 : AdjMatrix 9 := paddedMatrix 9 142319947522265630327326
private def tag290 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (33965, [0, 1, 7, 2, 5, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101880, [0, 8, 6, 3, 4, 1, 2]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad290 : checkPaddedMatrix 9 8201701451 142319947522265630327326 = true := by decide +kernel
private theorem tagOK290 : checkTags B290 models tag290 = true := by decide +kernel
private theorem deg290 : degree B290 0 = 4 := by decide +kernel
private theorem score290 : evalTaggedGroups groups B290 tag290 = -338440180702980898934280 := by decide +kernel

theorem checked290 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 290))) < 0 := by
  change evalPreparedRows rows (matrix 9 8201701451) < 0
  have eq : B290 = matrix 9 8201701451 := paddedMatrix_eq pad290
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B290 tag290 deg290 modelsChecked tagOK290, score290]
  decide +kernel

private def B291 : AdjMatrix 9 := paddedMatrix 9 142337671933387935711774
private def tag291 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (101606, [0, 8, 4, 5, 1, 2, 3]), (34028, [0, 6, 7, 3, 4, 1, 2]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101606, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad291 : checkPaddedMatrix 9 8204599371 142337671933387935711774 = true := by decide +kernel
private theorem tagOK291 : checkTags B291 models tag291 = true := by decide +kernel
private theorem deg291 : degree B291 0 = 4 := by decide +kernel
private theorem score291 : evalTaggedGroups groups B291 tag291 = -336853482408401889446064 := by decide +kernel

theorem checked291 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 291))) < 0 := by
  change evalPreparedRows rows (matrix 9 8204599371) < 0
  have eq : B291 = matrix 9 8204599371 := paddedMatrix_eq pad291
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B291 tag291 deg291 modelsChecked tagOK291, score291]
  decide +kernel

end DegreeFourStarNinetyOne
