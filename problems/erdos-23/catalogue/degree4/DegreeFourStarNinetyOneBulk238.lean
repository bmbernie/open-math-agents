import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B476 : AdjMatrix 9 := paddedMatrix 9 786496112735659651105310
private def tag476 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 3, 5, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 3, 7, 4, 6, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad476 : checkPaddedMatrix 9 44611944523 786496112735659651105310 = true := by decide +kernel
private theorem tagOK476 : checkTags B476 models tag476 = true := by decide +kernel
private theorem deg476 : degree B476 0 = 4 := by decide +kernel
private theorem score476 : evalTaggedGroups groups B476 tag476 = -336856529353545279079992 := by decide +kernel

theorem checked476 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 476))) < 0 := by
  change evalPreparedRows rows (matrix 9 44611944523) < 0
  have eq : B476 = matrix 9 44611944523 := paddedMatrix_eq pad476
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B476 tag476 deg476 modelsChecked tagOK476, score476]
  decide +kernel

private def B477 : AdjMatrix 9 := paddedMatrix 9 805348106466455842062878
private def tag477 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 2, 5, 1, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 2, 4, 1]), (33965, [0, 3, 8, 1, 6, 2, 4]), (101740, [0, 7, 8, 1, 3, 2, 4])]
  | _ => []

private theorem pad477 : checkPaddedMatrix 9 45676249163 805348106466455842062878 = true := by decide +kernel
private theorem tagOK477 : checkTags B477 models tag477 = true := by decide +kernel
private theorem deg477 : degree B477 0 = 4 := by decide +kernel
private theorem score477 : evalTaggedGroups groups B477 tag477 = -336855417970830766852968 := by decide +kernel

theorem checked477 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 477))) < 0 := by
  change evalPreparedRows rows (matrix 9 45676249163) < 0
  have eq : B477 = matrix 9 45676249163 := paddedMatrix_eq pad477
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B477 tag477 deg477 modelsChecked tagOK477, score477]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B478 : AdjMatrix 9 := paddedMatrix 9 805348685179007959171614
private def tag478 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 2, 5, 1, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 2, 4, 1]), (33965, [0, 3, 8, 1, 6, 2, 4]), (101740, [0, 7, 8, 1, 3, 2, 4])]
  | _ => []

private theorem pad478 : checkPaddedMatrix 9 45677297739 805348685179007959171614 = true := by decide +kernel
private theorem tagOK478 : checkTags B478 models tag478 = true := by decide +kernel
private theorem deg478 : degree B478 0 = 4 := by decide +kernel
private theorem score478 : evalTaggedGroups groups B478 tag478 = -336856545296841381752664 := by decide +kernel

theorem checked478 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 478))) < 0 := by
  change evalPreparedRows rows (matrix 9 45677297739) < 0
  have eq : B478 = matrix 9 45677297739 := paddedMatrix_eq pad478
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B478 tag478 deg478 modelsChecked tagOK478, score478]
  decide +kernel

private def B479 : AdjMatrix 9 := paddedMatrix 9 834164370397286082282014
private def tag479 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33877, [0, 3, 5, 7, 1, 2, 4]), (34028, [0, 8, 5, 3, 4, 1, 2]), (34028, [0, 6, 7, 3, 4, 1, 2]), (33877, [0, 4, 6, 8, 1, 2, 3]), (34028, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad479 : checkPaddedMatrix 9 47396167755 834164370397286082282014 = true := by decide +kernel
private theorem tagOK479 : checkTags B479 models tag479 = true := by decide +kernel
private theorem deg479 : degree B479 0 = 4 := by decide +kernel
private theorem score479 : evalTaggedGroups groups B479 tag479 = -336864689174072184188544 := by decide +kernel

theorem checked479 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 479))) < 0 := by
  change evalPreparedRows rows (matrix 9 47396167755) < 0
  have eq : B479 = matrix 9 47396167755 := paddedMatrix_eq pad479
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B479 tag479 deg479 modelsChecked tagOK479, score479]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B480 : AdjMatrix 9 := paddedMatrix 9 918652610821553207509534
private def tag480 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 1, 8, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (33955, [0, 2, 4, 7, 5, 1, 3]), (33955, [0, 1, 2, 5, 8, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (34028, [0, 6, 8, 1, 3, 2, 4]), (34028, [0, 7, 8, 1, 4, 2, 3])]
  | _ => []

private theorem pad480 : checkPaddedMatrix 9 52110299211 918652610821553207509534 = true := by decide +kernel
private theorem tagOK480 : checkTags B480 models tag480 = true := by decide +kernel
private theorem deg480 : degree B480 0 = 4 := by decide +kernel
private theorem score480 : evalTaggedGroups groups B480 tag480 = -336855485718545171133888 := by decide +kernel

theorem checked480 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 480))) < 0 := by
  change evalPreparedRows rows (matrix 9 52110299211) < 0
  have eq : B480 = matrix 9 52110299211 := paddedMatrix_eq pad480
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B480 tag480 deg480 modelsChecked tagOK480, score480]
  decide +kernel

private def B481 : AdjMatrix 9 := paddedMatrix 9 928097344211704044847646
private def tag481 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 2, 8, 1, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33877, [0, 4, 5, 7, 1, 2, 3]), (33955, [0, 2, 4, 5, 8, 1, 3]), (33955, [0, 3, 4, 7, 6, 1, 2]), (34028, [0, 6, 8, 2, 3, 1, 4]), (34028, [0, 7, 8, 2, 4, 1, 3])]
  | _ => []

private theorem pad481 : checkPaddedMatrix 9 52647182411 928097344211704044847646 = true := by decide +kernel
private theorem tagOK481 : checkTags B481 models tag481 = true := by decide +kernel
private theorem deg481 : degree B481 0 = 4 := by decide +kernel
private theorem score481 : evalTaggedGroups groups B481 tag481 = -336860977808650196948256 := by decide +kernel

theorem checked481 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 481))) < 0 := by
  change evalPreparedRows rows (matrix 9 52647182411) < 0
  have eq : B481 = matrix 9 52647182411 := paddedMatrix_eq pad481
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B481 tag481 deg481 modelsChecked tagOK481, score481]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B482 : AdjMatrix 9 := paddedMatrix 9 928097488047611872281118
private def tag482 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 2, 8, 1, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33955, [0, 3, 4, 7, 5, 1, 2]), (33955, [0, 2, 3, 5, 8, 1, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (34028, [0, 6, 8, 2, 4, 1, 3]), (34028, [0, 7, 8, 2, 4, 1, 3])]
  | _ => []

private theorem pad482 : checkPaddedMatrix 9 52647436363 928097488047611872281118 = true := by decide +kernel
private theorem tagOK482 : checkTags B482 models tag482 = true := by decide +kernel
private theorem deg482 : degree B482 0 = 4 := by decide +kernel
private theorem score482 : evalTaggedGroups groups B482 tag482 = -336852703579826671807968 := by decide +kernel

theorem checked482 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 482))) < 0 := by
  change evalPreparedRows rows (matrix 9 52647436363) < 0
  have eq : B482 = matrix 9 52647436363 := paddedMatrix_eq pad482
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B482 tag482 deg482 modelsChecked tagOK482, score482]
  decide +kernel

private def B483 : AdjMatrix 9 := paddedMatrix 9 928393074838254909669918
private def tag483 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 2, 8, 1, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 3, 2, 4]), (34028, [0, 7, 5, 1, 4, 2, 3]), (33955, [0, 1, 2, 8, 5, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (34028, [0, 6, 8, 2, 3, 1, 4]), (34028, [0, 7, 8, 2, 4, 1, 3])]
  | _ => []

private theorem pad483 : checkPaddedMatrix 9 52715325515 928393074838254909669918 = true := by decide +kernel
private theorem tagOK483 : checkTags B483 models tag483 = true := by decide +kernel
private theorem deg483 : degree B483 0 = 4 := by decide +kernel
private theorem score483 : evalTaggedGroups groups B483 tag483 = -336863284033876009083648 := by decide +kernel

theorem checked483 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 483))) < 0 := by
  change evalPreparedRows rows (matrix 9 52715325515) < 0
  have eq : B483 = matrix 9 52715325515 := paddedMatrix_eq pad483
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B483 tag483 deg483 modelsChecked tagOK483, score483]
  decide +kernel

end DegreeFourStarNinetyOne
