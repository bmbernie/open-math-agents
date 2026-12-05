import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B436 : AdjMatrix 9 := paddedMatrix 9 482055086011427055862302
private def tag436 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad436 : checkPaddedMatrix 9 27464581195 482055086011427055862302 = true := by decide +kernel
private theorem tagOK436 : checkTags B436 models tag436 = true := by decide +kernel
private theorem deg436 : degree B436 0 = 4 := by decide +kernel
private theorem score436 : evalTaggedGroups groups B436 tag436 = -336862154349708012851472 := by decide +kernel

theorem checked436 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 436))) < 0 := by
  change evalPreparedRows rows (matrix 9 27464581195) < 0
  have eq : B436 = matrix 9 27464581195 := paddedMatrix_eq pad436
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B436 tag436 deg436 modelsChecked tagOK436, score436]
  decide +kernel

private def B437 : AdjMatrix 9 := paddedMatrix 9 482055230131004588294686
private def tag437 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad437 : checkPaddedMatrix 9 27464843339 482055230131004588294686 = true := by decide +kernel
private theorem tagOK437 : checkTags B437 models tag437 = true := by decide +kernel
private theorem deg437 : degree B437 0 = 4 := by decide +kernel
private theorem score437 : evalTaggedGroups groups B437 tag437 = -336862835230056714136224 := by decide +kernel

theorem checked437 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 437))) < 0 := by
  change evalPreparedRows rows (matrix 9 27464843339) < 0
  have eq : B437 = matrix 9 27464843339 := paddedMatrix_eq pad437
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B437 tag437 deg437 modelsChecked tagOK437, score437]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B438 : AdjMatrix 9 := paddedMatrix 9 482073532755500765479454
private def tag438 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36076, [0, 7, 5, 4, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (36216, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad438 : checkPaddedMatrix 9 27468775499 482073532755500765479454 = true := by decide +kernel
private theorem tagOK438 : checkTags B438 models tag438 = true := by decide +kernel
private theorem deg438 : degree B438 0 = 4 := by decide +kernel
private theorem score438 : evalTaggedGroups groups B438 tag438 = -336871908472515829624224 := by decide +kernel

theorem checked438 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 438))) < 0 := by
  change evalPreparedRows rows (matrix 9 27468775499) < 0
  have eq : B438 = matrix 9 27468775499 := paddedMatrix_eq pad438
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B438 tag438 deg438 modelsChecked tagOK438, score438]
  decide +kernel

private def B439 : AdjMatrix 9 := paddedMatrix 9 482073676875078297911838
private def tag439 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 3, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36216, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad439 : checkPaddedMatrix 9 27469037643 482073676875078297911838 = true := by decide +kernel
private theorem tagOK439 : checkTags B439 models tag439 = true := by decide +kernel
private theorem deg439 : degree B439 0 = 4 := by decide +kernel
private theorem score439 : evalTaggedGroups groups B439 tag439 = -336848696863283820434688 := by decide +kernel

theorem checked439 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 439))) < 0 := by
  change evalPreparedRows rows (matrix 9 27469037643) < 0
  have eq : B439 = matrix 9 27469037643 := paddedMatrix_eq pad439
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B439 tag439 deg439 modelsChecked tagOK439, score439]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B440 : AdjMatrix 9 := paddedMatrix 9 482592491268464494182942
private def tag440 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (34028, [0, 5, 7, 1, 3, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (34028, [0, 6, 7, 1, 4, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad440 : checkPaddedMatrix 9 27586469963 482592491268464494182942 = true := by decide +kernel
private theorem tagOK440 : checkTags B440 models tag440 = true := by decide +kernel
private theorem deg440 : degree B440 0 = 4 := by decide +kernel
private theorem score440 : evalTaggedGroups groups B440 tag440 = -336860309477539919076912 := by decide +kernel

theorem checked440 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 440))) < 0 := by
  change evalPreparedRows rows (matrix 9 27586469963) < 0
  have eq : B440 = matrix 9 27586469963 := paddedMatrix_eq pad440
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B440 tag440 deg440 modelsChecked tagOK440, score440]
  decide +kernel

private def B441 : AdjMatrix 9 := paddedMatrix 9 482592491552134199181854
private def tag441 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 1, 4, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 6, 7, 1, 4, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad441 : checkPaddedMatrix 9 27586478155 482592491552134199181854 = true := by decide +kernel
private theorem tagOK441 : checkTags B441 models tag441 = true := by decide +kernel
private theorem deg441 : degree B441 0 = 4 := by decide +kernel
private theorem score441 : evalTaggedGroups groups B441 tag441 = -336859153691110768716048 := by decide +kernel

theorem checked441 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 441))) < 0 := by
  change evalPreparedRows rows (matrix 9 27586478155) < 0
  have eq : B441 = matrix 9 27586478155 := paddedMatrix_eq pad441
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B441 tag441 deg441 modelsChecked tagOK441, score441]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B442 : AdjMatrix 9 := paddedMatrix 9 482629384756611946840606
private def tag442 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (36076, [0, 7, 6, 4, 1, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad442 : checkPaddedMatrix 9 27594858571 482629384756611946840606 = true := by decide +kernel
private theorem tagOK442 : checkTags B442 models tag442 = true := by decide +kernel
private theorem deg442 : degree B442 0 = 4 := by decide +kernel
private theorem score442 : evalTaggedGroups groups B442 tag442 = -336858896906903609837568 := by decide +kernel

theorem checked442 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 442))) < 0 := by
  change evalPreparedRows rows (matrix 9 27594858571) < 0
  have eq : B442 = matrix 9 27594858571 := paddedMatrix_eq pad442
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B442 tag442 deg442 modelsChecked tagOK442, score442]
  decide +kernel

private def B443 : AdjMatrix 9 := paddedMatrix 9 482647831784372507640350
private def tag443 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36076, [0, 8, 6, 4, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad443 : checkPaddedMatrix 9 27599061067 482647831784372507640350 = true := by decide +kernel
private theorem tagOK443 : checkTags B443 models tag443 = true := by decide +kernel
private theorem deg443 : degree B443 0 = 4 := by decide +kernel
private theorem score443 : evalTaggedGroups groups B443 tag443 = -336858804497274351270336 := by decide +kernel

theorem checked443 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 443))) < 0 := by
  change evalPreparedRows rows (matrix 9 27599061067) < 0
  have eq : B443 = matrix 9 27599061067 := paddedMatrix_eq pad443
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B443 tag443 deg443 modelsChecked tagOK443, score443]
  decide +kernel

end DegreeFourStarNinetyOne
