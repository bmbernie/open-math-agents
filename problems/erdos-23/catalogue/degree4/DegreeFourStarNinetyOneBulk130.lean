import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B260 : AdjMatrix 9 := paddedMatrix 9 141947947945660256862750
private def tag260 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36070, [0, 6, 1, 5, 2, 3, 4]), (101606, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (105976, [0, 7, 6, 1, 2, 3, 4]), (105976, [0, 8, 6, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad260 : checkPaddedMatrix 9 8116439115 141947947945660256862750 = true := by decide +kernel
private theorem tagOK260 : checkTags B260 models tag260 = true := by decide +kernel
private theorem deg260 : degree B260 0 = 4 := by decide +kernel
private theorem score260 : evalTaggedGroups groups B260 tag260 = -1865113230171846152900160 := by decide +kernel

theorem checked260 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 260))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116439115) < 0
  have eq : B260 = matrix 9 8116439115 := paddedMatrix_eq pad260
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B260 tag260 deg260 modelsChecked tagOK260, score260]
  decide +kernel

private def B261 : AdjMatrix 9 := paddedMatrix 9 141947948086397753606686
private def tag261 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 3, 4]), (101880, [0, 7, 5, 1, 2, 3, 4]), (101880, [0, 8, 5, 1, 2, 3, 4]), (105976, [0, 7, 6, 1, 2, 3, 4]), (105976, [0, 8, 6, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad261 : checkPaddedMatrix 9 8116443211 141947948086397753606686 = true := by decide +kernel
private theorem tagOK261 : checkTags B261 models tag261 = true := by decide +kernel
private theorem deg261 : degree B261 0 = 4 := by decide +kernel
private theorem score261 : evalTaggedGroups groups B261 tag261 = -2573002902652790108128704 := by decide +kernel

theorem checked261 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 261))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116443211) < 0
  have eq : B261 = matrix 9 8116443211 := paddedMatrix_eq pad261
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B261 tag261 deg261 modelsChecked tagOK261, score261]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B262 : AdjMatrix 9 := paddedMatrix 9 141947948510809233539614
private def tag262 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1246, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101752, [0, 6, 5, 1, 4, 2, 3]), (101880, [0, 7, 5, 1, 4, 2, 3]), (101880, [0, 8, 5, 1, 4, 2, 3]), (105976, [0, 7, 6, 1, 2, 3, 4]), (105976, [0, 8, 6, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad262 : checkPaddedMatrix 9 8116455499 141947948510809233539614 = true := by decide +kernel
private theorem tagOK262 : checkTags B262 models tag262 = true := by decide +kernel
private theorem deg262 : degree B262 0 = 4 := by decide +kernel
private theorem score262 : evalTaggedGroups groups B262 tag262 = -336852708469156110245472 := by decide +kernel

theorem checked262 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 262))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116455499) < 0
  have eq : B262 = matrix 9 8116455499 := paddedMatrix_eq pad262
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B262 tag262 deg262 modelsChecked tagOK262, score262]
  decide +kernel

private def B263 : AdjMatrix 9 := paddedMatrix 9 141947984189957243077150
private def tag263 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (101606, [0, 7, 3, 5, 1, 2, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (101606, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad263 : checkPaddedMatrix 9 8116510795 141947984189957243077150 = true := by decide +kernel
private theorem tagOK263 : checkTags B263 models tag263 = true := by decide +kernel
private theorem deg263 : degree B263 0 = 4 := by decide +kernel
private theorem score263 : evalTaggedGroups groups B263 tag263 = -3405550116498882920898624 := by decide +kernel

theorem checked263 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 263))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116510795) < 0
  have eq : B263 = matrix 9 8116510795 := paddedMatrix_eq pad263
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B263 tag263 deg263 modelsChecked tagOK263, score263]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B264 : AdjMatrix 9 := paddedMatrix 9 141947984473626948076062
private def tag264 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (101606, [0, 7, 4, 5, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (101606, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad264 : checkPaddedMatrix 9 8116518987 141947984473626948076062 = true := by decide +kernel
private theorem tagOK264 : checkTags B264 models tag264 = true := by decide +kernel
private theorem deg264 : degree B264 0 = 4 := by decide +kernel
private theorem score264 : evalTaggedGroups groups B264 tag264 = -13254613496707201115711616 := by decide +kernel

theorem checked264 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 264))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116518987) < 0
  have eq : B264 = matrix 9 8116518987 := paddedMatrix_eq pad264
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B264 tag264 deg264 modelsChecked tagOK264, score264]
  decide +kernel

private def B265 : AdjMatrix 9 := paddedMatrix 9 141948128729561110610462
private def tag265 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (101880, [0, 7, 5, 2, 4, 1, 3]), (101880, [0, 8, 5, 2, 4, 1, 3]), (101880, [0, 7, 6, 3, 4, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad265 : checkPaddedMatrix 9 8116785227 141948128729561110610462 = true := by decide +kernel
private theorem tagOK265 : checkTags B265 models tag265 = true := by decide +kernel
private theorem deg265 : degree B265 0 = 4 := by decide +kernel
private theorem score265 : evalTaggedGroups groups B265 tag265 = -3758589477715780732076352 := by decide +kernel

theorem checked265 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 265))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116785227) < 0
  have eq : B265 = matrix 9 8116785227 := paddedMatrix_eq pad265
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B265 tag265 deg265 modelsChecked tagOK265, score265]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B266 : AdjMatrix 9 := paddedMatrix 9 141948128870302885544478
private def tag266 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (101880, [0, 7, 5, 3, 4, 1, 2]), (101880, [0, 8, 5, 3, 4, 1, 2]), (101880, [0, 7, 6, 3, 4, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad266 : checkPaddedMatrix 9 8116789323 141948128870302885544478 = true := by decide +kernel
private theorem tagOK266 : checkTags B266 models tag266 = true := by decide +kernel
private theorem deg266 : degree B266 0 = 4 := by decide +kernel
private theorem score266 : evalTaggedGroups groups B266 tag266 = -9537033227593586043594240 := by decide +kernel

theorem checked266 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 266))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116789323) < 0
  have eq : B266 = matrix 9 8116789323 := paddedMatrix_eq pad266
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B266 tag266 deg266 modelsChecked tagOK266, score266]
  decide +kernel

private def B267 : AdjMatrix 9 := paddedMatrix 9 141948200998265684443678
private def tag267 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 1, 3, 4, 2]), (1246, [0, 6, 2, 3, 4, 1]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(481355, [0, 3, 4, 1, 2, 6, 5]), (105976, [0, 7, 5, 1, 3, 4, 2]), (105976, [0, 8, 5, 1, 3, 4, 2]), (105976, [0, 7, 6, 2, 3, 4, 1]), (105976, [0, 8, 6, 2, 3, 4, 1]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad267 : checkPaddedMatrix 9 8116922443 141948200998265684443678 = true := by decide +kernel
private theorem tagOK267 : checkTags B267 models tag267 = true := by decide +kernel
private theorem deg267 : degree B267 0 = 4 := by decide +kernel
private theorem score267 : evalTaggedGroups groups B267 tag267 = -336851061144843542962176 := by decide +kernel

theorem checked267 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 267))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116922443) < 0
  have eq : B267 = matrix 9 8116922443 := paddedMatrix_eq pad267
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B267 tag267 deg267 modelsChecked tagOK267, score267]
  decide +kernel

end DegreeFourStarNinetyOne
