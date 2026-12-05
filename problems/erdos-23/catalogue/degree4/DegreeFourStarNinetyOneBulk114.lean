import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B228 : AdjMatrix 9 := paddedMatrix 9 141837195423606731424286
private def tag228 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 3, 5, 2, 4]), (33965, [0, 1, 7, 4, 5, 2, 3]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 1, 3, 4, 2]), (101880, [0, 8, 6, 1, 3, 2, 4]), (101880, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad228 : checkPaddedMatrix 9 8091142219 141837195423606731424286 = true := by decide +kernel
private theorem tagOK228 : checkTags B228 models tag228 = true := by decide +kernel
private theorem deg228 : degree B228 0 = 4 := by decide +kernel
private theorem score228 : evalTaggedGroups groups B228 tag228 = -336853839950202198383280 := by decide +kernel

theorem checked228 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 228))) < 0 := by
  change evalPreparedRows rows (matrix 9 8091142219) < 0
  have eq : B228 = matrix 9 8091142219 := paddedMatrix_eq pad228
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B228 tag228 deg228 modelsChecked tagOK228, score228]
  decide +kernel

private def B229 : AdjMatrix 9 := paddedMatrix 9 141837304009167477342750
private def tag229 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 4, 7, 1, 6, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad229 : checkPaddedMatrix 9 8091353163 141837304009167477342750 = true := by decide +kernel
private theorem tagOK229 : checkTags B229 models tag229 = true := by decide +kernel
private theorem deg229 : degree B229 0 = 4 := by decide +kernel
private theorem score229 : evalTaggedGroups groups B229 tag229 = -7249799269749763023862320 := by decide +kernel

theorem checked229 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 229))) < 0 := by
  change evalPreparedRows rows (matrix 9 8091353163) < 0
  have eq : B229 = matrix 9 8091353163 := paddedMatrix_eq pad229
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B229 tag229 deg229 modelsChecked tagOK229, score229]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B230 : AdjMatrix 9 := paddedMatrix 9 141837339543184263856670
private def tag230 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (101606, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 1, 4, 6, 7, 2, 3]), (101880, [0, 8, 6, 1, 4, 2, 3]), (101880, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad230 : checkPaddedMatrix 9 8091404363 141837339543184263856670 = true := by decide +kernel
private theorem tagOK230 : checkTags B230 models tag230 = true := by decide +kernel
private theorem deg230 : degree B230 0 = 4 := by decide +kernel
private theorem score230 : evalTaggedGroups groups B230 tag230 = -9285116726179162008847152 := by decide +kernel

theorem checked230 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 230))) < 0 := by
  change evalPreparedRows rows (matrix 9 8091404363) < 0
  have eq : B230 = matrix 9 8091404363 := paddedMatrix_eq pad230
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B230 tag230 deg230 modelsChecked tagOK230, score230]
  decide +kernel

private def B231 : AdjMatrix 9 := paddedMatrix 9 141874124940551219790366
private def tag231 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 1, 2, 4, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 3, 4]), (36070, [0, 7, 1, 5, 2, 4, 3]), (101606, [0, 8, 1, 5, 2, 3, 4]), (101752, [0, 7, 6, 2, 3, 1, 4]), (101880, [0, 8, 6, 2, 3, 1, 4]), (105976, [0, 8, 7, 1, 2, 4, 3])]
  | _ => []

private theorem pad231 : checkPaddedMatrix 9 8099596363 141874124940551219790366 = true := by decide +kernel
private theorem tagOK231 : checkTags B231 models tag231 = true := by decide +kernel
private theorem deg231 : degree B231 0 = 4 := by decide +kernel
private theorem score231 : evalTaggedGroups groups B231 tag231 = -612219399087524248336032 := by decide +kernel

theorem checked231 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 231))) < 0 := by
  change evalPreparedRows rows (matrix 9 8099596363) < 0
  have eq : B231 = matrix 9 8099596363 := paddedMatrix_eq pad231
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B231 tag231 deg231 modelsChecked tagOK231, score231]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B232 : AdjMatrix 9 := paddedMatrix 9 141874161110085735531038
private def tag232 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 3, 4]), (36344, [0, 7, 5, 1, 2, 4, 3]), (101880, [0, 8, 5, 1, 2, 3, 4]), (481355, [0, 1, 2, 3, 4, 7, 6]), (105976, [0, 8, 6, 1, 2, 3, 4]), (105976, [0, 8, 7, 1, 2, 4, 3])]
  | _ => []

private theorem pad232 : checkPaddedMatrix 9 8099665995 141874161110085735531038 = true := by decide +kernel
private theorem tagOK232 : checkTags B232 models tag232 = true := by decide +kernel
private theorem deg232 : degree B232 0 = 4 := by decide +kernel
private theorem score232 : evalTaggedGroups groups B232 tag232 = -3756846671059963179612960 := by decide +kernel

theorem checked232 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 232))) < 0 := by
  change evalPreparedRows rows (matrix 9 8099665995) < 0
  have eq : B232 = matrix 9 8099665995 := paddedMatrix_eq pad232
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B232 tag232 deg232 modelsChecked tagOK232, score232]
  decide +kernel

private def B233 : AdjMatrix 9 := paddedMatrix 9 141874197497314930000414
private def tag233 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 2, 4, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36070, [0, 7, 4, 5, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36070, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (105976, [0, 8, 7, 1, 2, 4, 3])]
  | _ => []

private theorem pad233 : checkPaddedMatrix 9 8099741771 141874197497314930000414 = true := by decide +kernel
private theorem tagOK233 : checkTags B233 models tag233 = true := by decide +kernel
private theorem deg233 : degree B233 0 = 4 := by decide +kernel
private theorem score233 : evalTaggedGroups groups B233 tag233 = -3510653949142765845527952 := by decide +kernel

theorem checked233 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 233))) < 0 := by
  change evalPreparedRows rows (matrix 9 8099741771) < 0
  have eq : B233 = matrix 9 8099741771 := paddedMatrix_eq pad233
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B233 tag233 deg233 modelsChecked tagOK233, score233]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B234 : AdjMatrix 9 := paddedMatrix 9 141874269836388256383518
private def tag234 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 2, 4, 1, 3]), (1246, [0, 7, 1, 2, 4, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 5, 6, 4, 2, 3, 1]), (101752, [0, 7, 5, 4, 3, 1, 2]), (101880, [0, 8, 5, 3, 4, 1, 2]), (36344, [0, 7, 6, 2, 4, 1, 3]), (101880, [0, 8, 6, 2, 4, 1, 3]), (105976, [0, 8, 7, 1, 2, 4, 3])]
  | _ => []

private theorem pad234 : checkPaddedMatrix 9 8099881035 141874269836388256383518 = true := by decide +kernel
private theorem tagOK234 : checkTags B234 models tag234 = true := by decide +kernel
private theorem deg234 : degree B234 0 = 4 := by decide +kernel
private theorem score234 : evalTaggedGroups groups B234 tag234 = -1813968695879309832733440 := by decide +kernel

theorem checked234 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 234))) < 0 := by
  change evalPreparedRows rows (matrix 9 8099881035) < 0
  have eq : B234 = matrix 9 8099881035 := paddedMatrix_eq pad234
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B234 tag234 deg234 modelsChecked tagOK234, score234]
  decide +kernel

private def B235 : AdjMatrix 9 := paddedMatrix 9 141874305229663267963422
private def tag235 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 4, 3]), (1246, [0, 7, 1, 2, 4, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 4, 3]), (36344, [0, 7, 5, 1, 2, 4, 3]), (101880, [0, 8, 5, 1, 2, 3, 4]), (473163, [0, 1, 2, 4, 3, 6, 7]), (105976, [0, 8, 6, 1, 2, 4, 3]), (105976, [0, 8, 7, 1, 2, 4, 3])]
  | _ => []

private theorem pad235 : checkPaddedMatrix 9 8099928139 141874305229663267963422 = true := by decide +kernel
private theorem tagOK235 : checkTags B235 models tag235 = true := by decide +kernel
private theorem deg235 : degree B235 0 = 4 := by decide +kernel
private theorem score235 : evalTaggedGroups groups B235 tag235 = -1506205224758434870027296 := by decide +kernel

theorem checked235 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 235))) < 0 := by
  change evalPreparedRows rows (matrix 9 8099928139) < 0
  have eq : B235 = matrix 9 8099928139 := paddedMatrix_eq pad235
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B235 tag235 deg235 modelsChecked tagOK235, score235]
  decide +kernel

end DegreeFourStarNinetyOne
