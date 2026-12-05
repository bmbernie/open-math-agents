import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B276 : AdjMatrix 9 := paddedMatrix 9 141948562902509360185886
private def tag276 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (101606, [0, 7, 3, 5, 1, 2, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (101606, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad276 : checkPaddedMatrix 9 8117559371 141948562902509360185886 = true := by decide +kernel
private theorem tagOK276 : checkTags B276 models tag276 = true := by decide +kernel
private theorem deg276 : degree B276 0 = 4 := by decide +kernel
private theorem score276 : evalTaggedGroups groups B276 tag276 = -14595306619988556322017408 := by decide +kernel

theorem checked276 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 276))) < 0 := by
  change evalPreparedRows rows (matrix 9 8117559371) < 0
  have eq : B276 = matrix 9 8117559371 := paddedMatrix_eq pad276
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B276 tag276 deg276 modelsChecked tagOK276, score276]
  decide +kernel

private def B277 : AdjMatrix 9 := paddedMatrix 9 142021631825130608329246
private def tag277 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36066, [0, 7, 3, 6, 1, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad277 : checkPaddedMatrix 9 8133034059 142021631825130608329246 = true := by decide +kernel
private theorem tagOK277 : checkTags B277 models tag277 = true := by decide +kernel
private theorem deg277 : degree B277 0 = 4 := by decide +kernel
private theorem score277 : evalTaggedGroups groups B277 tag277 = -336856589761397771550960 := by decide +kernel

theorem checked277 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 277))) < 0 := by
  change evalPreparedRows rows (matrix 9 8133034059) < 0
  have eq : B277 = matrix 9 8133034059 := paddedMatrix_eq pad277
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B277 tag277 deg277 modelsChecked tagOK277, score277]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B278 : AdjMatrix 9 := paddedMatrix 9 142021775944708140761630
private def tag278 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad278 : checkPaddedMatrix 9 8133296203 142021775944708140761630 = true := by decide +kernel
private theorem tagOK278 : checkTags B278 models tag278 = true := by decide +kernel
private theorem deg278 : degree B278 0 = 4 := by decide +kernel
private theorem score278 : evalTaggedGroups groups B278 tag278 = -336854324758942108476144 := by decide +kernel

theorem checked278 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 278))) < 0 := by
  change evalPreparedRows rows (matrix 9 8133296203) < 0
  have eq : B278 = matrix 9 8133296203 := paddedMatrix_eq pad278
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B278 tag278 deg278 modelsChecked tagOK278, score278]
  decide +kernel

private def B279 : AdjMatrix 9 := paddedMatrix 9 142022210537682725437982
private def tag279 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36066, [0, 7, 3, 6, 1, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad279 : checkPaddedMatrix 9 8134082635 142022210537682725437982 = true := by decide +kernel
private theorem tagOK279 : checkTags B279 models tag279 = true := by decide +kernel
private theorem deg279 : degree B279 0 = 4 := by decide +kernel
private theorem score279 : evalTaggedGroups groups B279 tag279 = -336859095101433891135552 := by decide +kernel

theorem checked279 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 279))) < 0 := by
  change evalPreparedRows rows (matrix 9 8134082635) < 0
  have eq : B279 = matrix 9 8134082635 := paddedMatrix_eq pad279
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B279 tag279 deg279 modelsChecked tagOK279, score279]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B280 : AdjMatrix 9 := paddedMatrix 9 142058525313295173747230
private def tag280 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36076, [0, 7, 5, 4, 1, 3, 2]), (101606, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101880, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad280 : checkPaddedMatrix 9 8141422667 142058525313295173747230 = true := by decide +kernel
private theorem tagOK280 : checkTags B280 models tag280 = true := by decide +kernel
private theorem deg280 : degree B280 0 = 4 := by decide +kernel
private theorem score280 : evalTaggedGroups groups B280 tag280 = -336855381041641192869456 := by decide +kernel

theorem checked280 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 280))) < 0 := by
  change evalPreparedRows rows (matrix 9 8141422667) < 0
  have eq : B280 = matrix 9 8141422667 := paddedMatrix_eq pad280
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B280 tag280 deg280 modelsChecked tagOK280, score280]
  decide +kernel

private def B281 : AdjMatrix 9 := paddedMatrix 9 142059104025847290855966
private def tag281 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36076, [0, 7, 5, 4, 1, 3, 2]), (101606, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101880, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad281 : checkPaddedMatrix 9 8142471243 142059104025847290855966 = true := by decide +kernel
private theorem tagOK281 : checkTags B281 models tag281 = true := by decide +kernel
private theorem deg281 : degree B281 0 = 4 := by decide +kernel
private theorem score281 : evalTaggedGroups groups B281 tag281 = -336858230612036429668512 := by decide +kernel

theorem checked281 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 281))) < 0 := by
  change evalPreparedRows rows (matrix 9 8142471243) < 0
  have eq : B281 = matrix 9 8142471243 := paddedMatrix_eq pad281
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B281 tag281 deg281 modelsChecked tagOK281, score281]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B282 : AdjMatrix 9 := paddedMatrix 9 142095418801442626404894
private def tag282 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (101612, [0, 7, 5, 4, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36070, [0, 7, 3, 6, 1, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad282 : checkPaddedMatrix 9 8149811275 142095418801442626404894 = true := by decide +kernel
private theorem tagOK282 : checkTags B282 models tag282 = true := by decide +kernel
private theorem deg282 : degree B282 0 = 4 := by decide +kernel
private theorem score282 : evalTaggedGroups groups B282 tag282 = -1878033900471490410145200 := by decide +kernel

theorem checked282 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 282))) < 0 := by
  change evalPreparedRows rows (matrix 9 8149811275) < 0
  have eq : B282 = matrix 9 8149811275 := paddedMatrix_eq pad282
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B282 tag282 deg282 modelsChecked tagOK282, score282]
  decide +kernel

private def B283 : AdjMatrix 9 := paddedMatrix 9 142095997513994743513630
private def tag283 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (101612, [0, 7, 5, 4, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36070, [0, 7, 3, 6, 1, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad283 : checkPaddedMatrix 9 8150859851 142095997513994743513630 = true := by decide +kernel
private theorem tagOK283 : checkTags B283 models tag283 = true := by decide +kernel
private theorem deg283 : degree B283 0 = 4 := by decide +kernel
private theorem score283 : evalTaggedGroups groups B283 tag283 = -336853734105182843013408 := by decide +kernel

theorem checked283 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 283))) < 0 := by
  change evalPreparedRows rows (matrix 9 8150859851) < 0
  have eq : B283 = matrix 9 8150859851 := paddedMatrix_eq pad283
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B283 tag283 deg283 modelsChecked tagOK283, score283]
  decide +kernel

end DegreeFourStarNinetyOne
