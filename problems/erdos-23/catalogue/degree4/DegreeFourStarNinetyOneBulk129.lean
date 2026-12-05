import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B258 : AdjMatrix 9 := paddedMatrix 9 141947803830463591072286
private def tag258 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (101606, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (101880, [0, 7, 6, 1, 2, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad258 : checkPaddedMatrix 9 8116176971 141947803830463591072286 = true := by decide +kernel
private theorem tagOK258 : checkTags B258 models tag258 = true := by decide +kernel
private theorem deg258 : degree B258 0 = 4 := by decide +kernel
private theorem score258 : evalTaggedGroups groups B258 tag258 = -5335047823516588410660288 := by decide +kernel

theorem checked258 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 258))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116176971) < 0
  have eq : B258 = matrix 9 8116176971 := paddedMatrix_eq pad258
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B258 tag258 deg258 modelsChecked tagOK258, score258]
  decide +kernel

private def B259 : AdjMatrix 9 := paddedMatrix 9 141947804041574118556190
private def tag259 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 2, 4]), (101606, [0, 7, 3, 5, 1, 2, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (101880, [0, 7, 6, 1, 2, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad259 : checkPaddedMatrix 9 8116183115 141947804041574118556190 = true := by decide +kernel
private theorem tagOK259 : checkTags B259 models tag259 = true := by decide +kernel
private theorem deg259 : degree B259 0 = 4 := by decide +kernel
private theorem score259 : evalTaggedGroups groups B259 tag259 = -4961981710892631773816928 := by decide +kernel

theorem checked259 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 259))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116183115) < 0
  have eq : B259 = matrix 9 8116183115 := paddedMatrix_eq pad259
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B259 tag259 deg259 modelsChecked tagOK259, score259]
  decide +kernel

end DegreeFourStarNinetyOne
