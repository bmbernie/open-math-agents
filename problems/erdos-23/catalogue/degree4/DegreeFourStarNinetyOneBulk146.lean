import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B292 : AdjMatrix 9 := paddedMatrix 9 142374600955552174883358
private def tag292 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (36066, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 7, 6, 1, 4, 2, 3]), (101880, [0, 8, 6, 1, 4, 2, 3]), (101880, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad292 : checkPaddedMatrix 9 8213039179 142374600955552174883358 = true := by decide +kernel
private theorem tagOK292 : checkTags B292 models tag292 = true := by decide +kernel
private theorem deg292 : degree B292 0 = 4 := by decide +kernel
private theorem score292 : evalTaggedGroups groups B292 tag292 = -7744297598431963076281248 := by decide +kernel

theorem checked292 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 292))) < 0 := by
  change evalPreparedRows rows (matrix 9 8213039179) < 0
  have eq : B292 = matrix 9 8213039179 := paddedMatrix_eq pad292
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B292 tag292 deg292 modelsChecked tagOK292, score292]
  decide +kernel

private def B293 : AdjMatrix 9 := paddedMatrix 9 142411314374472674705950
private def tag293 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (33955, [0, 2, 4, 7, 5, 1, 3]), (101606, [0, 8, 2, 5, 1, 3, 4]), (34028, [0, 7, 6, 3, 4, 1, 2]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101606, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad293 : checkPaddedMatrix 9 8221102155 142411314374472674705950 = true := by decide +kernel
private theorem tagOK293 : checkTags B293 models tag293 = true := by decide +kernel
private theorem deg293 : degree B293 0 = 4 := by decide +kernel
private theorem score293 : evalTaggedGroups groups B293 tag293 = -2970769354849239975569088 := by decide +kernel

theorem checked293 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 293))) < 0 := by
  change evalPreparedRows rows (matrix 9 8221102155) < 0
  have eq : B293 = matrix 9 8221102155 := paddedMatrix_eq pad293
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B293 tag293 deg293 modelsChecked tagOK293, score293]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B294 : AdjMatrix 9 := paddedMatrix 9 142448244597307897971230
private def tag294 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 5, 6, 3, 1, 4, 2]), (36216, [0, 5, 7, 4, 2, 3, 1]), (101880, [0, 8, 5, 3, 4, 1, 2]), (101740, [0, 7, 6, 1, 3, 2, 4]), (101880, [0, 8, 6, 1, 3, 2, 4]), (101880, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad294 : checkPaddedMatrix 9 8229576779 142448244597307897971230 = true := by decide +kernel
private theorem tagOK294 : checkTags B294 models tag294 = true := by decide +kernel
private theorem deg294 : degree B294 0 = 4 := by decide +kernel
private theorem score294 : evalTaggedGroups groups B294 tag294 = -10066918486724868956443632 := by decide +kernel

theorem checked294 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 294))) < 0 := by
  change evalPreparedRows rows (matrix 9 8229576779) < 0
  have eq : B294 = matrix 9 8229576779 := paddedMatrix_eq pad294
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B294 tag294 deg294 modelsChecked tagOK294, score294]
  decide +kernel

private def B295 : AdjMatrix 9 := paddedMatrix 9 142595930570332645491230
private def tag295 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 2, 7, 1, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (34028, [0, 5, 7, 2, 3, 1, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (34028, [0, 6, 7, 2, 4, 1, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101606, [0, 8, 2, 7, 1, 3, 4])]
  | _ => []

private theorem pad295 : checkPaddedMatrix 9 8263311435 142595930570332645491230 = true := by decide +kernel
private theorem tagOK295 : checkTags B295 models tag295 = true := by decide +kernel
private theorem deg295 : degree B295 0 = 4 := by decide +kernel
private theorem score295 : evalTaggedGroups groups B295 tag295 = -336856159402472005233408 := by decide +kernel

theorem checked295 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 295))) < 0 := by
  change evalPreparedRows rows (matrix 9 8263311435) < 0
  have eq : B295 = matrix 9 8263311435 := paddedMatrix_eq pad295
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B295 tag295 deg295 modelsChecked tagOK295, score295]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B296 : AdjMatrix 9 := paddedMatrix 9 142614377314406355108382
private def tag296 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36076, [0, 7, 5, 3, 1, 2, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (36076, [0, 7, 6, 4, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad296 : checkPaddedMatrix 9 8267505739 142614377314406355108382 = true := by decide +kernel
private theorem tagOK296 : checkTags B296 models tag296 = true := by decide +kernel
private theorem deg296 : degree B296 0 = 4 := by decide +kernel
private theorem score296 : evalTaggedGroups groups B296 tag296 = -336858656413599719763696 := by decide +kernel

theorem checked296 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 296))) < 0 := by
  change evalPreparedRows rows (matrix 9 8267505739) < 0
  have eq : B296 = matrix 9 8267505739 := paddedMatrix_eq pad296
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B296 tag296 deg296 modelsChecked tagOK296, score296]
  decide +kernel

private def B297 : AdjMatrix 9 := paddedMatrix 9 142614377598076060107294
private def tag297 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36076, [0, 7, 6, 4, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad297 : checkPaddedMatrix 9 8267513931 142614377598076060107294 = true := by decide +kernel
private theorem tagOK297 : checkTags B297 models tag297 = true := by decide +kernel
private theorem deg297 : degree B297 0 = 4 := by decide +kernel
private theorem score297 : evalTaggedGroups groups B297 tag297 = -19933449134919272263901952 := by decide +kernel

theorem checked297 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 297))) < 0 := by
  change evalPreparedRows rows (matrix 9 8267513931) < 0
  have eq : B297 = matrix 9 8267513931 := paddedMatrix_eq pad297
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B297 tag297 deg297 modelsChecked tagOK297, score297]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B298 : AdjMatrix 9 := paddedMatrix 9 142614521994751997575710
private def tag298 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (101740, [0, 5, 7, 1, 2, 3, 4]), (101880, [0, 8, 5, 3, 4, 1, 2]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101880, [0, 8, 6, 3, 4, 1, 2]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad298 : checkPaddedMatrix 9 8267784267 142614521994751997575710 = true := by decide +kernel
private theorem tagOK298 : checkTags B298 models tag298 = true := by decide +kernel
private theorem deg298 : degree B298 0 = 4 := by decide +kernel
private theorem score298 : evalTaggedGroups groups B298 tag298 = -14475158060214693419027424 := by decide +kernel

theorem checked298 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 298))) < 0 := by
  change evalPreparedRows rows (matrix 9 8267784267) < 0
  have eq : B298 = matrix 9 8267784267 := paddedMatrix_eq pad298
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B298 tag298 deg298 modelsChecked tagOK298, score298]
  decide +kernel

private def B299 : AdjMatrix 9 := paddedMatrix 9 142632824342166915908126
private def tag299 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (101606, [0, 8, 4, 5, 1, 2, 3]), (34028, [0, 6, 7, 3, 4, 1, 2]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101606, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad299 : checkPaddedMatrix 9 8271708235 142632824342166915908126 = true := by decide +kernel
private theorem tagOK299 : checkTags B299 models tag299 = true := by decide +kernel
private theorem deg299 : degree B299 0 = 4 := by decide +kernel
private theorem score299 : evalTaggedGroups groups B299 tag299 = -14248088552903499785873664 := by decide +kernel

theorem checked299 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 299))) < 0 := by
  change evalPreparedRows rows (matrix 9 8271708235) < 0
  have eq : B299 = matrix 9 8271708235 := paddedMatrix_eq pad299
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B299 tag299 deg299 modelsChecked tagOK299, score299]
  decide +kernel

end DegreeFourStarNinetyOne
