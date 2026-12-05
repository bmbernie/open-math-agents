import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B348 : AdjMatrix 9 := paddedMatrix 9 198690617321725469590046
private def tag348 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36076, [0, 7, 5, 4, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad348 : checkPaddedMatrix 9 11355308107 198690617321725469590046 = true := by decide +kernel
private theorem tagOK348 : checkTags B348 models tag348 = true := by decide +kernel
private theorem deg348 : degree B348 0 = 4 := by decide +kernel
private theorem score348 : evalTaggedGroups groups B348 tag348 = -336860717715716902584624 := by decide +kernel

theorem checked348 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 348))) < 0 := by
  change evalPreparedRows rows (matrix 9 11355308107) < 0
  have eq : B348 = matrix 9 11355308107 := paddedMatrix_eq pad348
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B348 tag348 deg348 modelsChecked tagOK348, score348]
  decide +kernel

private def B349 : AdjMatrix 9 := paddedMatrix 9 198987487853762291630622
private def tag349 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36076, [0, 7, 6, 3, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad349 : checkPaddedMatrix 9 11421368395 198987487853762291630622 = true := by decide +kernel
private theorem tagOK349 : checkTags B349 models tag349 = true := by decide +kernel
private theorem deg349 : degree B349 0 = 4 := by decide +kernel
private theorem score349 : evalTaggedGroups groups B349 tag349 = -336857530376354658979824 := by decide +kernel

theorem checked349 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 349))) < 0 := by
  change evalPreparedRows rows (matrix 9 11421368395) < 0
  have eq : B349 = matrix 9 11421368395 := paddedMatrix_eq pad349
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B349 tag349 deg349 modelsChecked tagOK349, score349]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B350 : AdjMatrix 9 := paddedMatrix 9 198988066566314408739358
private def tag350 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 3, 2]), (36076, [0, 7, 6, 3, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad350 : checkPaddedMatrix 9 11422416971 198988066566314408739358 = true := by decide +kernel
private theorem tagOK350 : checkTags B350 models tag350 = true := by decide +kernel
private theorem deg350 : degree B350 0 = 4 := by decide +kernel
private theorem score350 : evalTaggedGroups groups B350 tag350 = -336859451133314287691088 := by decide +kernel

theorem checked350 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 350))) < 0 := by
  change evalPreparedRows rows (matrix 9 11422416971) < 0
  have eq : B350 = matrix 9 11422416971 := paddedMatrix_eq pad350
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B350 tag350 deg350 modelsChecked tagOK350, score350]
  decide +kernel

private def B351 : AdjMatrix 9 := paddedMatrix 9 217247929269878037905950
private def tag351 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (33955, [0, 1, 4, 5, 7, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33877, [0, 1, 6, 7, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36070, [0, 8, 1, 7, 2, 3, 4])]
  | _ => []

private theorem pad351 : checkPaddedMatrix 9 12353355851 217247929269878037905950 = true := by decide +kernel
private theorem tagOK351 : checkTags B351 models tag351 = true := by decide +kernel
private theorem deg351 : degree B351 0 = 4 := by decide +kernel
private theorem score351 : evalTaggedGroups groups B351 tag351 = -9519632426462443488579024 := by decide +kernel

theorem checked351 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 351))) < 0 := by
  change evalPreparedRows rows (matrix 9 12353355851) < 0
  have eq : B351 = matrix 9 12353355851 := paddedMatrix_eq pad351
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B351 tag351 deg351 modelsChecked tagOK351, score351]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B352 : AdjMatrix 9 := paddedMatrix 9 217247965298675073614366
private def tag352 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 4, 1, 3]), (33955, [0, 1, 4, 5, 7, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 2, 6, 7, 3, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36070, [0, 8, 1, 7, 2, 3, 4])]
  | _ => []

private theorem pad352 : checkPaddedMatrix 9 12353421387 217247965298675073614366 = true := by decide +kernel
private theorem tagOK352 : checkTags B352 models tag352 = true := by decide +kernel
private theorem deg352 : degree B352 0 = 4 := by decide +kernel
private theorem score352 : evalTaggedGroups groups B352 tag352 = -336858501767694492118176 := by decide +kernel

theorem checked352 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 352))) < 0 := by
  change evalPreparedRows rows (matrix 9 12353421387) < 0
  have eq : B352 = matrix 9 12353421387 := paddedMatrix_eq pad352
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B352 tag352 deg352 modelsChecked tagOK352, score352]
  decide +kernel

private def B353 : AdjMatrix 9 := paddedMatrix 9 217284244045473373454878
private def tag353 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 1, 7, 2, 6, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad353 : checkPaddedMatrix 9 12360695883 217284244045473373454878 = true := by decide +kernel
private theorem tagOK353 : checkTags B353 models tag353 = true := by decide +kernel
private theorem deg353 : degree B353 0 = 4 := by decide +kernel
private theorem score353 : evalTaggedGroups groups B353 tag353 = -4523979260181897279836064 := by decide +kernel

theorem checked353 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 353))) < 0 := by
  change evalPreparedRows rows (matrix 9 12360695883) < 0
  have eq : B353 = matrix 9 12360695883 := paddedMatrix_eq pad353
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B353 tag353 deg353 modelsChecked tagOK353, score353]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B354 : AdjMatrix 9 := paddedMatrix 9 217284532280247571677726
private def tag354 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 4, 6, 1, 5, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad354 : checkPaddedMatrix 9 12361220171 217284532280247571677726 = true := by decide +kernel
private theorem tagOK354 : checkTags B354 models tag354 = true := by decide +kernel
private theorem deg354 : degree B354 0 = 4 := by decide +kernel
private theorem score354 : evalTaggedGroups groups B354 tag354 = -336855849779722511860272 := by decide +kernel

theorem checked354 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 354))) < 0 := by
  change evalPreparedRows rows (matrix 9 12361220171) < 0
  have eq : B354 = matrix 9 12361220171 := paddedMatrix_eq pad354
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B354 tag354 deg354 modelsChecked tagOK354, score354]
  decide +kernel

private def B355 : AdjMatrix 9 := paddedMatrix 9 217284822758025490563614
private def tag355 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 1, 7, 2, 6, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad355 : checkPaddedMatrix 9 12361744459 217284822758025490563614 = true := by decide +kernel
private theorem tagOK355 : checkTags B355 models tag355 = true := by decide +kernel
private theorem deg355 : degree B355 0 = 4 := by decide +kernel
private theorem score355 : evalTaggedGroups groups B355 tag355 = -5340011124283809413884560 := by decide +kernel

theorem checked355 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 355))) < 0 := by
  change evalPreparedRows rows (matrix 9 12361744459) < 0
  have eq : B355 = matrix 9 12361744459 := paddedMatrix_eq pad355
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B355 tag355 deg355 modelsChecked tagOK355, score355]
  decide +kernel

end DegreeFourStarNinetyOne
