import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B428 : AdjMatrix 9 := paddedMatrix 9 481760077722225608098334
private def tag428 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad428 : checkPaddedMatrix 9 27397734475 481760077722225608098334 = true := by decide +kernel
private theorem tagOK428 : checkTags B428 models tag428 = true := by decide +kernel
private theorem deg428 : degree B428 0 = 4 := by decide +kernel
private theorem score428 : evalTaggedGroups groups B428 tag428 = -14071566469508160215464656 := by decide +kernel

theorem checked428 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 428))) < 0 := by
  change evalPreparedRows rows (matrix 9 27397734475) < 0
  have eq : B428 = matrix 9 27397734475 := paddedMatrix_eq pad428
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B428 tag428 deg428 modelsChecked tagOK428, score428]
  decide +kernel

private def B429 : AdjMatrix 9 := paddedMatrix 9 481778380346721785283102
private def tag429 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (36216, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad429 : checkPaddedMatrix 9 27401666635 481778380346721785283102 = true := by decide +kernel
private theorem tagOK429 : checkTags B429 models tag429 = true := by decide +kernel
private theorem deg429 : degree B429 0 = 4 := by decide +kernel
private theorem score429 : evalTaggedGroups groups B429 tag429 = -336867284584514901009744 := by decide +kernel

theorem checked429 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 429))) < 0 := by
  change evalPreparedRows rows (matrix 9 27401666635) < 0
  have eq : B429 = matrix 9 27401666635 := paddedMatrix_eq pad429
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B429 tag429 deg429 modelsChecked tagOK429, score429]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B430 : AdjMatrix 9 := paddedMatrix 9 481778524466299317715486
private def tag430 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 3, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36216, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad430 : checkPaddedMatrix 9 27401928779 481778524466299317715486 = true := by decide +kernel
private theorem tagOK430 : checkTags B430 models tag430 = true := by decide +kernel
private theorem deg430 : degree B430 0 = 4 := by decide +kernel
private theorem score430 : evalTaggedGroups groups B430 tag430 = -10409216122131407285279040 := by decide +kernel

theorem checked430 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 430))) < 0 := by
  change evalPreparedRows rows (matrix 9 27401928779) < 0
  have eq : B430 = matrix 9 27401928779 := paddedMatrix_eq pad430
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B430 tag430 deg430 modelsChecked tagOK430, score430]
  decide +kernel

private def B431 : AdjMatrix 9 := paddedMatrix 9 481852311451373069074974
private def tag431 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 4, 7, 1, 6, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad431 : checkPaddedMatrix 9 27418705995 481852311451373069074974 = true := by decide +kernel
private theorem tagOK431 : checkTags B431 models tag431 = true := by decide +kernel
private theorem deg431 : degree B431 0 = 4 := by decide +kernel
private theorem score431 : evalTaggedGroups groups B431 tag431 = -336850559509342551452640 := by decide +kernel

theorem checked431 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 431))) < 0 := by
  change evalPreparedRows rows (matrix 9 27418705995) < 0
  have eq : B431 = matrix 9 27418705995 := paddedMatrix_eq pad431
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B431 tag431 deg431 modelsChecked tagOK431, score431]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B432 : AdjMatrix 9 := paddedMatrix 9 481999745495519042404894
private def tag432 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (34028, [0, 5, 7, 1, 3, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 1, 3, 6, 7, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad432 : checkPaddedMatrix 9 27451990091 481999745495519042404894 = true := by decide +kernel
private theorem tagOK432 : checkTags B432 models tag432 = true := by decide +kernel
private theorem deg432 : degree B432 0 = 4 := by decide +kernel
private theorem score432 : evalTaggedGroups groups B432 tag432 = -336858257723003642004912 := by decide +kernel

theorem checked432 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 432))) < 0 := by
  change evalPreparedRows rows (matrix 9 27451990091) < 0
  have eq : B432 = matrix 9 27451990091 := paddedMatrix_eq pad432
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B432 tag432 deg432 modelsChecked tagOK432, score432]
  decide +kernel

private def B433 : AdjMatrix 9 := paddedMatrix 9 481999745779188747403806
private def tag433 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (34028, [0, 5, 7, 1, 4, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 3, 6, 7, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad433 : checkPaddedMatrix 9 27451998283 481999745779188747403806 = true := by decide +kernel
private theorem tagOK433 : checkTags B433 models tag433 = true := by decide +kernel
private theorem deg433 : degree B433 0 = 4 := by decide +kernel
private theorem score433 : evalTaggedGroups groups B433 tag433 = -336857120895339931227264 := by decide +kernel

theorem checked433 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 433))) < 0 := by
  change evalPreparedRows rows (matrix 9 27451998283) < 0
  have eq : B433 = matrix 9 27451998283 := paddedMatrix_eq pad433
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B433 tag433 deg433 modelsChecked tagOK433, score433]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B434 : AdjMatrix 9 := paddedMatrix 9 482036639267336200061470
private def tag434 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36076, [0, 7, 5, 4, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 3, 6, 1, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad434 : checkPaddedMatrix 9 27460386891 482036639267336200061470 = true := by decide +kernel
private theorem tagOK434 : checkTags B434 models tag434 = true := by decide +kernel
private theorem deg434 : degree B434 0 = 4 := by decide +kernel
private theorem score434 : evalTaggedGroups groups B434 tag434 = -336854677633249315310352 := by decide +kernel

theorem checked434 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 434))) < 0 := by
  change evalPreparedRows rows (matrix 9 27460386891) < 0
  have eq : B434 = matrix 9 27460386891 := paddedMatrix_eq pad434
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B434 tag434 deg434 modelsChecked tagOK434, score434]
  decide +kernel

private def B435 : AdjMatrix 9 := paddedMatrix 9 482036783386913732493854
private def tag435 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad435 : checkPaddedMatrix 9 27460649035 482036783386913732493854 = true := by decide +kernel
private theorem tagOK435 : checkTags B435 models tag435 = true := by decide +kernel
private theorem deg435 : degree B435 0 = 4 := by decide +kernel
private theorem score435 : evalTaggedGroups groups B435 tag435 = -336854844802216879539552 := by decide +kernel

theorem checked435 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 435))) < 0 := by
  change evalPreparedRows rows (matrix 9 27460649035) < 0
  have eq : B435 = matrix 9 27460649035 := paddedMatrix_eq pad435
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B435 tag435 deg435 modelsChecked tagOK435, score435]
  decide +kernel

end DegreeFourStarNinetyOne
