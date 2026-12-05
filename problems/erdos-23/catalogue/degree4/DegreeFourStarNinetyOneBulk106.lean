import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B212 : AdjMatrix 9 := paddedMatrix 9 141727201964811572675102
private def tag212 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad212 : checkPaddedMatrix 9 8067227723 141727201964811572675102 = true := by decide +kernel
private theorem tagOK212 : checkTags B212 models tag212 = true := by decide +kernel
private theorem deg212 : degree B212 0 = 4 := by decide +kernel
private theorem score212 : evalTaggedGroups groups B212 tag212 = -336860081126443493792640 := by decide +kernel

theorem checked212 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 212))) < 0 := by
  change evalPreparedRows rows (matrix 9 8067227723) < 0
  have eq : B212 = matrix 9 8067227723 := paddedMatrix_eq pad212
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B212 tag212 deg212 modelsChecked tagOK212, score212]
  decide +kernel

private def B213 : AdjMatrix 9 := paddedMatrix 9 141745070280020016366110
private def tag213 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (101606, [0, 8, 4, 5, 1, 2, 3]), (33955, [0, 3, 4, 6, 7, 1, 2]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101606, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad213 : checkPaddedMatrix 9 8070381643 141745070280020016366110 = true := by decide +kernel
private theorem tagOK213 : checkTags B213 models tag213 = true := by decide +kernel
private theorem deg213 : degree B213 0 = 4 := by decide +kernel
private theorem score213 : evalTaggedGroups groups B213 tag213 = -336853276319060081860176 := by decide +kernel

theorem checked213 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 213))) < 0 := by
  change evalPreparedRows rows (matrix 9 8070381643) < 0
  have eq : B213 = matrix 9 8070381643 := paddedMatrix_eq pad213
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B213 tag213 deg213 modelsChecked tagOK213, score213]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B214 : AdjMatrix 9 := paddedMatrix 9 141763372904516193550878
private def tag214 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (101606, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101880, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad214 : checkPaddedMatrix 9 8074313803 141763372904516193550878 = true := by decide +kernel
private theorem tagOK214 : checkTags B214 models tag214 = true := by decide +kernel
private theorem deg214 : degree B214 0 = 4 := by decide +kernel
private theorem score214 : evalTaggedGroups groups B214 tag214 = -336854817748220121794880 := by decide +kernel

theorem checked214 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 214))) < 0 := by
  change evalPreparedRows rows (matrix 9 8074313803) < 0
  have eq : B214 = matrix 9 8074313803 := paddedMatrix_eq pad214
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B214 tag214 deg214 modelsChecked tagOK214, score214]
  decide +kernel

private def B215 : AdjMatrix 9 := paddedMatrix 9 141763951617068310659614
private def tag215 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (101606, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101880, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad215 : checkPaddedMatrix 9 8075362379 141763951617068310659614 = true := by decide +kernel
private theorem tagOK215 : checkTags B215 models tag215 = true := by decide +kernel
private theorem deg215 : degree B215 0 = 4 := by decide +kernel
private theorem score215 : evalTaggedGroups groups B215 tag215 = -336857664023874151271856 := by decide +kernel

theorem checked215 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 215))) < 0 := by
  change evalPreparedRows rows (matrix 9 8075362379) < 0
  have eq : B215 = matrix 9 8075362379 := paddedMatrix_eq pad215
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B215 tag215 deg215 modelsChecked tagOK215, score215]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B216 : AdjMatrix 9 := paddedMatrix 9 141781783125004112019998
private def tag216 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 2, 1, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (101880, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad216 : checkPaddedMatrix 9 8078428235 141781783125004112019998 = true := by decide +kernel
private theorem tagOK216 : checkTags B216 models tag216 = true := by decide +kernel
private theorem deg216 : degree B216 0 = 4 := by decide +kernel
private theorem score216 : evalTaggedGroups groups B216 tag216 = -336854127435616615663584 := by decide +kernel

theorem checked216 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 216))) < 0 := by
  change evalPreparedRows rows (matrix 9 8078428235) < 0
  have eq : B216 = matrix 9 8078428235 := paddedMatrix_eq pad216
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B216 tag216 deg216 modelsChecked tagOK216, score216]
  decide +kernel

private def B217 : AdjMatrix 9 := paddedMatrix 9 141782469923955875922462
private def tag217 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (101880, [0, 8, 6, 2, 3, 1, 4]), (101880, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad217 : checkPaddedMatrix 9 8079673419 141782469923955875922462 = true := by decide +kernel
private theorem tagOK217 : checkTags B217 models tag217 = true := by decide +kernel
private theorem deg217 : degree B217 0 = 4 := by decide +kernel
private theorem score217 : evalTaggedGroups groups B217 tag217 = -4779265786062573607521696 := by decide +kernel

theorem checked217 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 217))) < 0 := by
  change evalPreparedRows rows (matrix 9 8079673419) < 0
  have eq : B217 = matrix 9 8079673419 := paddedMatrix_eq pad217
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B217 tag217 deg217 modelsChecked tagOK217, score217]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B218 : AdjMatrix 9 := paddedMatrix 9 141782614043533408354846
private def tag218 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 2, 3, 1, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36066, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 3, 4, 1]), (101880, [0, 8, 6, 2, 4, 1, 3]), (101880, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad218 : checkPaddedMatrix 9 8079935563 141782614043533408354846 = true := by decide +kernel
private theorem tagOK218 : checkTags B218 models tag218 = true := by decide +kernel
private theorem deg218 : degree B218 0 = 4 := by decide +kernel
private theorem score218 : evalTaggedGroups groups B218 tag218 = -6207464301011143490032992 := by decide +kernel

theorem checked218 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 218))) < 0 := by
  change evalPreparedRows rows (matrix 9 8079935563) < 0
  have eq : B218 = matrix 9 8079935563 := paddedMatrix_eq pad218
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B218 tag218 deg218 modelsChecked tagOK218, score218]
  decide +kernel

private def B219 : AdjMatrix 9 := paddedMatrix 9 141800229869077821637150
private def tag219 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36070, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36344, [0, 7, 6, 1, 2, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad219 : checkPaddedMatrix 9 8082622539 141800229869077821637150 = true := by decide +kernel
private theorem tagOK219 : checkTags B219 models tag219 = true := by decide +kernel
private theorem deg219 : degree B219 0 = 4 := by decide +kernel
private theorem score219 : evalTaggedGroups groups B219 tag219 = -3127611383585131795965936 := by decide +kernel

theorem checked219 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 219))) < 0 := by
  change evalPreparedRows rows (matrix 9 8082622539) < 0
  have eq : B219 = matrix 9 8082622539 := paddedMatrix_eq pad219
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B219 tag219 deg219 modelsChecked tagOK219, score219]
  decide +kernel

end DegreeFourStarNinetyOne
