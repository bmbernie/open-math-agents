import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B204 : AdjMatrix 9 := paddedMatrix 9 132485203044313235489310
private def tag204 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 2, 4]), (36070, [0, 7, 3, 5, 2, 4, 1]), (36070, [0, 8, 3, 5, 2, 4, 1]), (101752, [0, 7, 6, 2, 1, 3, 4]), (101752, [0, 8, 6, 2, 1, 3, 4]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad204 : checkPaddedMatrix 9 7576166475 132485203044313235489310 = true := by decide +kernel
private theorem tagOK204 : checkTags B204 models tag204 = true := by decide +kernel
private theorem deg204 : degree B204 0 = 4 := by decide +kernel
private theorem score204 : evalTaggedGroups groups B204 tag204 = -562432519147525710576768 := by decide +kernel

theorem checked204 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 204))) < 0 := by
  change evalPreparedRows rows (matrix 9 7576166475) < 0
  have eq : B204 = matrix 9 7576166475 := paddedMatrix_eq pad204
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B204 tag204 deg204 modelsChecked tagOK204, score204]
  decide +kernel

private def B205 : AdjMatrix 9 := paddedMatrix 9 132485311484751331475998
private def tag205 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(101740, [0, 6, 5, 1, 4, 2, 3]), (101752, [0, 7, 5, 4, 1, 2, 3]), (101752, [0, 8, 5, 4, 1, 2, 3]), (36344, [0, 7, 6, 2, 3, 4, 1]), (36344, [0, 8, 6, 2, 3, 4, 1]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad205 : checkPaddedMatrix 9 7576373323 132485311484751331475998 = true := by decide +kernel
private theorem tagOK205 : checkTags B205 models tag205 = true := by decide +kernel
private theorem deg205 : degree B205 0 = 4 := by decide +kernel
private theorem score205 : evalTaggedGroups groups B205 tag205 = -3670409672883002814983424 := by decide +kernel

theorem checked205 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 205))) < 0 := by
  change evalPreparedRows rows (matrix 9 7576373323) < 0
  have eq : B205 = matrix 9 7576373323 := paddedMatrix_eq pad205
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B205 tag205 deg205 modelsChecked tagOK205, score205]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B206 : AdjMatrix 9 := paddedMatrix 9 132485383192696360010270
private def tag206 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36070, [0, 7, 3, 5, 2, 4, 1]), (36070, [0, 8, 3, 5, 2, 4, 1]), (36070, [0, 7, 4, 6, 2, 3, 1]), (36070, [0, 8, 4, 6, 2, 3, 1]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad206 : checkPaddedMatrix 9 7576494155 132485383192696360010270 = true := by decide +kernel
private theorem tagOK206 : checkTags B206 models tag206 = true := by decide +kernel
private theorem deg206 : degree B206 0 = 4 := by decide +kernel
private theorem score206 : evalTaggedGroups groups B206 tag206 = -3391016637676810243263552 := by decide +kernel

theorem checked206 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 206))) < 0 := by
  change evalPreparedRows rows (matrix 9 7576494155) < 0
  have eq : B206 = matrix 9 7576494155 := paddedMatrix_eq pad206
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B206 tag206 deg206 modelsChecked tagOK206, score206]
  decide +kernel

private def B207 : AdjMatrix 9 := paddedMatrix 9 132724436508301790118430
private def tag207 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 2, 4]), (101612, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 2, 4, 1]), (36344, [0, 7, 6, 1, 2, 4, 3]), (101752, [0, 8, 6, 2, 1, 3, 4]), (481355, [0, 2, 4, 1, 3, 8, 7])]
  | _ => []

private theorem pad207 : checkPaddedMatrix 9 7629643851 132724436508301790118430 = true := by decide +kernel
private theorem tagOK207 : checkTags B207 models tag207 = true := by decide +kernel
private theorem deg207 : degree B207 0 = 4 := by decide +kernel
private theorem score207 : evalTaggedGroups groups B207 tag207 = -4682081840959846527468048 := by decide +kernel

theorem checked207 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 207))) < 0 := by
  change evalPreparedRows rows (matrix 9 7629643851) < 0
  have eq : B207 = matrix 9 7629643851 := paddedMatrix_eq pad207
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B207 tag207 deg207 modelsChecked tagOK207, score207]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B208 : AdjMatrix 9 := paddedMatrix 9 132725015220853907227166
private def tag208 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 2, 4]), (101612, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 2, 4, 1]), (36344, [0, 7, 6, 1, 2, 4, 3]), (101752, [0, 8, 6, 2, 1, 3, 4]), (481355, [0, 2, 4, 1, 3, 8, 7])]
  | _ => []

private theorem pad208 : checkPaddedMatrix 9 7630692427 132725015220853907227166 = true := by decide +kernel
private theorem tagOK208 : checkTags B208 models tag208 = true := by decide +kernel
private theorem deg208 : degree B208 0 = 4 := by decide +kernel
private theorem score208 : evalTaggedGroups groups B208 tag208 = -3309759169910554008477456 := by decide +kernel

theorem checked208 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 208))) < 0 := by
  change evalPreparedRows rows (matrix 9 7630692427) < 0
  have eq : B208 = matrix 9 7630692427 := paddedMatrix_eq pad208
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B208 tag208 deg208 modelsChecked tagOK208, score208]
  decide +kernel

private def B209 : AdjMatrix 9 := paddedMatrix 9 141726623252259455566366
private def tag209 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad209 : checkPaddedMatrix 9 8066179147 141726623252259455566366 = true := by decide +kernel
private theorem tagOK209 : checkTags B209 models tag209 = true := by decide +kernel
private theorem deg209 : degree B209 0 = 4 := by decide +kernel
private theorem score209 : evalTaggedGroups groups B209 tag209 = -16561078278205663299482496 := by decide +kernel

theorem checked209 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 209))) < 0 := by
  change evalPreparedRows rows (matrix 9 8066179147) < 0
  have eq : B209 = matrix 9 8066179147 := paddedMatrix_eq pad209
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B209 tag209 deg209 modelsChecked tagOK209, score209]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B210 : AdjMatrix 9 := paddedMatrix 9 141726623535929160565278
private def tag210 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad210 : checkPaddedMatrix 9 8066187339 141726623535929160565278 = true := by decide +kernel
private theorem tagOK210 : checkTags B210 models tag210 = true := by decide +kernel
private theorem deg210 : degree B210 0 = 4 := by decide +kernel
private theorem score210 : evalTaggedGroups groups B210 tag210 = -2202303592544644232385552 := by decide +kernel

theorem checked210 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 210))) < 0 := by
  change evalPreparedRows rows (matrix 9 8066187339) < 0
  have eq : B210 = matrix 9 8066187339 := paddedMatrix_eq pad210
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B210 tag210 deg210 modelsChecked tagOK210, score210]
  decide +kernel

private def B211 : AdjMatrix 9 := paddedMatrix 9 141727129691717567463966
private def tag211 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 2, 5, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 3, 4]), (101880, [0, 8, 6, 2, 3, 1, 4]), (101880, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad211 : checkPaddedMatrix 9 8067090507 141727129691717567463966 = true := by decide +kernel
private theorem tagOK211 : checkTags B211 models tag211 = true := by decide +kernel
private theorem deg211 : degree B211 0 = 4 := by decide +kernel
private theorem score211 : evalTaggedGroups groups B211 tag211 = -336855885836905699890912 := by decide +kernel

theorem checked211 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 211))) < 0 := by
  change evalPreparedRows rows (matrix 9 8067090507) < 0
  have eq : B211 = matrix 9 8067090507 := paddedMatrix_eq pad211
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B211 tag211 deg211 modelsChecked tagOK211, score211]
  decide +kernel

end DegreeFourStarNinetyOne
