import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B468 : AdjMatrix 9 := paddedMatrix 9 691937658738777004573214
private def tag468 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 1, 4, 2, 3])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33965, [0, 3, 7, 2, 5, 1, 4]), (36066, [0, 8, 3, 5, 1, 4, 2]), (36066, [0, 7, 4, 6, 2, 3, 1]), (33965, [0, 4, 8, 1, 6, 2, 3]), (101740, [0, 7, 8, 1, 4, 2, 3])]
  | _ => []

private theorem pad468 : checkPaddedMatrix 9 39217274955 691937658738777004573214 = true := by decide +kernel
private theorem tagOK468 : checkTags B468 models tag468 = true := by decide +kernel
private theorem deg468 : degree B468 0 = 4 := by decide +kernel
private theorem score468 : evalTaggedGroups groups B468 tag468 = -336857890380875844040800 := by decide +kernel

theorem checked468 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 468))) < 0 := by
  change evalPreparedRows rows (matrix 9 39217274955) < 0
  have eq : B468 = matrix 9 39217274955 := paddedMatrix_eq pad468
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B468 tag468 deg468 modelsChecked tagOK468, score468]
  decide +kernel

private def B469 : AdjMatrix 9 := paddedMatrix 9 691938237451329121681950
private def tag469 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 1, 4, 2, 3])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33965, [0, 3, 7, 2, 5, 1, 4]), (36066, [0, 8, 3, 5, 1, 4, 2]), (36066, [0, 7, 4, 6, 2, 3, 1]), (33965, [0, 4, 8, 1, 6, 2, 3]), (101740, [0, 7, 8, 1, 4, 2, 3])]
  | _ => []

private theorem pad469 : checkPaddedMatrix 9 39218323531 691938237451329121681950 = true := by decide +kernel
private theorem tagOK469 : checkTags B469 models tag469 = true := by decide +kernel
private theorem deg469 : degree B469 0 = 4 := by decide +kernel
private theorem score469 : evalTaggedGroups groups B469 tag469 = -11248410609879369722578656 := by decide +kernel

theorem checked469 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 469))) < 0 := by
  change evalPreparedRows rows (matrix 9 39218323531) < 0
  have eq : B469 = matrix 9 39218323531 := paddedMatrix_eq pad469
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B469 tag469 deg469 modelsChecked tagOK469, score469]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B470 : AdjMatrix 9 := paddedMatrix 9 701364089640788261405214
private def tag470 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (36216, [0, 5, 7, 3, 1, 4, 2]), (36216, [0, 5, 8, 4, 2, 3, 1]), (36216, [0, 6, 7, 3, 1, 4, 2]), (36216, [0, 6, 8, 4, 2, 3, 1]), (101740, [0, 8, 7, 1, 3, 2, 4])]
  | _ => []

private theorem pad470 : checkPaddedMatrix 9 39750230091 701364089640788261405214 = true := by decide +kernel
private theorem tagOK470 : checkTags B470 models tag470 = true := by decide +kernel
private theorem deg470 : degree B470 0 = 4 := by decide +kernel
private theorem score470 : evalTaggedGroups groups B470 tag470 = -336850645460733644276160 := by decide +kernel

theorem checked470 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 470))) < 0 := by
  change evalPreparedRows rows (matrix 9 39750230091) < 0
  have eq : B470 = matrix 9 39750230091 := paddedMatrix_eq pad470
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B470 tag470 deg470 modelsChecked tagOK470, score470]
  decide +kernel

private def B471 : AdjMatrix 9 := paddedMatrix 9 720216517403790927004190
private def tag471 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (33965, [0, 3, 8, 4, 5, 1, 2]), (36066, [0, 7, 4, 6, 1, 2, 3]), (33965, [0, 4, 8, 3, 6, 1, 2]), (101740, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad471 : checkPaddedMatrix 9 40815304779 720216517403790927004190 = true := by decide +kernel
private theorem tagOK471 : checkTags B471 models tag471 = true := by decide +kernel
private theorem deg471 : degree B471 0 = 4 := by decide +kernel
private theorem score471 : evalTaggedGroups groups B471 tag471 = -336854789111660962492224 := by decide +kernel

theorem checked471 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 471))) < 0 := by
  change evalPreparedRows rows (matrix 9 40815304779) < 0
  have eq : B471 = matrix 9 40815304779 := paddedMatrix_eq pad471
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B471 tag471 deg471 modelsChecked tagOK471, score471]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B472 : AdjMatrix 9 := paddedMatrix 9 720217096116343044112926
private def tag472 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (33965, [0, 3, 8, 4, 5, 1, 2]), (36066, [0, 7, 4, 6, 1, 2, 3]), (33965, [0, 4, 8, 3, 6, 1, 2]), (101740, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad472 : checkPaddedMatrix 9 40816353355 720217096116343044112926 = true := by decide +kernel
private theorem tagOK472 : checkTags B472 models tag472 = true := by decide +kernel
private theorem deg472 : degree B472 0 = 4 := by decide +kernel
private theorem score472 : evalTaggedGroups groups B472 tag472 = -36335094748645220361386928 := by decide +kernel

theorem checked472 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 472))) < 0 := by
  change evalPreparedRows rows (matrix 9 40816353355) < 0
  have eq : B472 = matrix 9 40816353355 := paddedMatrix_eq pad472
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B472 tag472 deg472 modelsChecked tagOK472, score472]
  decide +kernel

private def B473 : AdjMatrix 9 := paddedMatrix 9 777569615734424144708126
private def tag473 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 2, 8, 1, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33877, [0, 4, 5, 7, 1, 2, 3]), (34028, [0, 5, 8, 2, 4, 1, 3]), (34028, [0, 7, 6, 3, 4, 1, 2]), (33955, [0, 2, 3, 6, 8, 1, 4]), (34028, [0, 7, 8, 2, 4, 1, 3])]
  | _ => []

private theorem pad473 : checkPaddedMatrix 9 44191465547 777569615734424144708126 = true := by decide +kernel
private theorem tagOK473 : checkTags B473 models tag473 = true := by decide +kernel
private theorem deg473 : degree B473 0 = 4 := by decide +kernel
private theorem score473 : evalTaggedGroups groups B473 tag473 = -336860318108593318732848 := by decide +kernel

theorem checked473 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 473))) < 0 := by
  change evalPreparedRows rows (matrix 9 44191465547) < 0
  have eq : B473 = matrix 9 44191465547 := paddedMatrix_eq pad473
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B473 tag473 deg473 modelsChecked tagOK473, score473]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B474 : AdjMatrix 9 := paddedMatrix 9 786495534023107533996574
private def tag474 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 3, 5, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 3, 7, 4, 6, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad474 : checkPaddedMatrix 9 44610895947 786495534023107533996574 = true := by decide +kernel
private theorem tagOK474 : checkTags B474 models tag474 = true := by decide +kernel
private theorem deg474 : degree B474 0 = 4 := by decide +kernel
private theorem score474 : evalTaggedGroups groups B474 tag474 = -16365842309019849153736248 := by decide +kernel

theorem checked474 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 474))) < 0 := by
  change evalPreparedRows rows (matrix 9 44610895947) < 0
  have eq : B474 = matrix 9 44610895947 := paddedMatrix_eq pad474
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B474 tag474 deg474 modelsChecked tagOK474, score474]
  decide +kernel

private def B475 : AdjMatrix 9 := paddedMatrix 9 786495678142685066428958
private def tag475 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 3, 5, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 4, 7, 3, 6, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad475 : checkPaddedMatrix 9 44611158091 786495678142685066428958 = true := by decide +kernel
private theorem tagOK475 : checkTags B475 models tag475 = true := by decide +kernel
private theorem deg475 : degree B475 0 = 4 := by decide +kernel
private theorem score475 : evalTaggedGroups groups B475 tag475 = -336864261618337814780904 := by decide +kernel

theorem checked475 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 475))) < 0 := by
  change evalPreparedRows rows (matrix 9 44611158091) < 0
  have eq : B475 = matrix 9 44611158091 := paddedMatrix_eq pad475
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B475 tag475 deg475 modelsChecked tagOK475, score475]
  decide +kernel

end DegreeFourStarNinetyOne
