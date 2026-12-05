import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B460 : AdjMatrix 9 := paddedMatrix 9 644640207199880412922398
private def tag460 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 2, 7, 1, 3, 4]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 2, 4, 5, 7, 1, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33955, [0, 2, 4, 6, 7, 1, 3]), (33955, [0, 3, 4, 6, 8, 1, 2]), (34028, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad460 : checkPaddedMatrix 9 36516151371 644640207199880412922398 = true := by decide +kernel
private theorem tagOK460 : checkTags B460 models tag460 = true := by decide +kernel
private theorem deg460 : degree B460 0 = 4 := by decide +kernel
private theorem score460 : evalTaggedGroups groups B460 tag460 = -336848312141142181827840 := by decide +kernel

theorem checked460 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 460))) < 0 := by
  change evalPreparedRows rows (matrix 9 36516151371) < 0
  have eq : B460 = matrix 9 36516151371 := paddedMatrix_eq pad460
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B460 tag460 deg460 modelsChecked tagOK460, score460]
  decide +kernel

private def B461 : AdjMatrix 9 := paddedMatrix 9 644750887673118729699870
private def tag461 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33877, [0, 4, 6, 7, 1, 2, 3]), (33955, [0, 3, 4, 6, 8, 1, 2]), (34028, [0, 7, 8, 3, 4, 1, 2])]
  | _ => []

private theorem pad461 : checkPaddedMatrix 9 36541317195 644750887673118729699870 = true := by decide +kernel
private theorem tagOK461 : checkTags B461 models tag461 = true := by decide +kernel
private theorem deg461 : degree B461 0 = 4 := by decide +kernel
private theorem score461 : evalTaggedGroups groups B461 tag461 = -336848505932107084695840 := by decide +kernel

theorem checked461 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 461))) < 0 := by
  change evalPreparedRows rows (matrix 9 36541317195) < 0
  have eq : B461 = matrix 9 36541317195 := paddedMatrix_eq pad461
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B461 tag461 deg461 modelsChecked tagOK461, score461]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B462 : AdjMatrix 9 := paddedMatrix 9 663658944604605249815070
private def tag462 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36216, [0, 5, 7, 4, 1, 2, 3]), (36216, [0, 5, 8, 2, 3, 4, 1]), (36216, [0, 6, 7, 4, 1, 3, 2]), (36216, [0, 6, 8, 3, 2, 4, 1]), (101740, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad462 : checkPaddedMatrix 9 37619519563 663658944604605249815070 = true := by decide +kernel
private theorem tagOK462 : checkTags B462 models tag462 = true := by decide +kernel
private theorem deg462 : degree B462 0 = 4 := by decide +kernel
private theorem score462 : evalTaggedGroups groups B462 tag462 = -9668644790889239184125664 := by decide +kernel

theorem checked462 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 462))) < 0 := by
  change evalPreparedRows rows (matrix 9 37619519563) < 0
  have eq : B462 = matrix 9 37619519563 := paddedMatrix_eq pad462
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B462 tag462 deg462 modelsChecked tagOK462, score462]
  decide +kernel

private def B463 : AdjMatrix 9 := paddedMatrix 9 663659450624037026611742
private def tag463 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 4, 1, 2, 3]), (36216, [0, 6, 8, 2, 3, 4, 1]), (101740, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad463 : checkPaddedMatrix 9 37620418635 663659450624037026611742 = true := by decide +kernel
private theorem tagOK463 : checkTags B463 models tag463 = true := by decide +kernel
private theorem deg463 : degree B463 0 = 4 := by decide +kernel
private theorem score463 : evalTaggedGroups groups B463 tag463 = -7101143889078425800483584 := by decide +kernel

theorem checked463 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 463))) < 0 := by
  change evalPreparedRows rows (matrix 9 37620418635) < 0
  have eq : B463 = matrix 9 37620418635 := paddedMatrix_eq pad463
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B463 tag463 deg463 modelsChecked tagOK463, score463]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B464 : AdjMatrix 9 := paddedMatrix 9 664251908157827413525022
private def tag464 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 4, 5, 2, 3]), (36066, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 6, 7, 1, 4, 2, 3]), (34227, [0, 2, 3, 6, 8, 1, 4]), (101740, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad464 : checkPaddedMatrix 9 37754374219 664251908157827413525022 = true := by decide +kernel
private theorem tagOK464 : checkTags B464 models tag464 = true := by decide +kernel
private theorem deg464 : degree B464 0 = 4 := by decide +kernel
private theorem score464 : evalTaggedGroups groups B464 tag464 = -4584583991376278796383784 := by decide +kernel

theorem checked464 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 464))) < 0 := by
  change evalPreparedRows rows (matrix 9 37754374219) < 0
  have eq : B464 = matrix 9 37754374219 := paddedMatrix_eq pad464
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B464 tag464 deg464 modelsChecked tagOK464, score464]
  decide +kernel

private def B465 : AdjMatrix 9 := paddedMatrix 9 682455815896599590355486
private def tag465 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33955, [0, 1, 4, 8, 5, 2, 3]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33955, [0, 2, 4, 8, 6, 1, 3]), (34028, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad465 : checkPaddedMatrix 9 38671616075 682455815896599590355486 = true := by decide +kernel
private theorem tagOK465 : checkTags B465 models tag465 = true := by decide +kernel
private theorem deg465 : degree B465 0 = 4 := by decide +kernel
private theorem score465 : evalTaggedGroups groups B465 tag465 = -336851594086592810115072 := by decide +kernel

theorem checked465 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 465))) < 0 := by
  change evalPreparedRows rows (matrix 9 38671616075) < 0
  have eq : B465 = matrix 9 38671616075 := paddedMatrix_eq pad465
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B465 tag465 deg465 modelsChecked tagOK465, score465]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B466 : AdjMatrix 9 := paddedMatrix 9 682456032284890261357086
private def tag466 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33877, [0, 3, 5, 7, 1, 2, 4]), (33955, [0, 3, 4, 8, 5, 1, 2]), (33955, [0, 3, 4, 6, 7, 1, 2]), (33877, [0, 4, 6, 8, 1, 2, 3]), (34028, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad466 : checkPaddedMatrix 9 38672015435 682456032284890261357086 = true := by decide +kernel
private theorem tagOK466 : checkTags B466 models tag466 = true := by decide +kernel
private theorem deg466 : degree B466 0 = 4 := by decide +kernel
private theorem score466 : evalTaggedGroups groups B466 tag466 = -336852057886251600586176 := by decide +kernel

theorem checked466 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 466))) < 0 := by
  change evalPreparedRows rows (matrix 9 38672015435) < 0
  have eq : B466 = matrix 9 38672015435 := paddedMatrix_eq pad466
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B466 tag466 deg466 modelsChecked tagOK466, score466]
  decide +kernel

private def B467 : AdjMatrix 9 := paddedMatrix 9 682456394609151707464222
private def tag467 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(34028, [0, 6, 5, 1, 2, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33955, [0, 1, 4, 8, 5, 2, 3]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33955, [0, 2, 4, 8, 6, 1, 3]), (34028, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad467 : checkPaddedMatrix 9 38672664651 682456394609151707464222 = true := by decide +kernel
private theorem tagOK467 : checkTags B467 models tag467 = true := by decide +kernel
private theorem deg467 : degree B467 0 = 4 := by decide +kernel
private theorem score467 : evalTaggedGroups groups B467 tag467 = -29173177724931967823957376 := by decide +kernel

theorem checked467 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 467))) < 0 := by
  change evalPreparedRows rows (matrix 9 38672664651) < 0
  have eq : B467 = matrix 9 38672664651 := paddedMatrix_eq pad467
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B467 tag467 deg467 modelsChecked tagOK467, score467]
  decide +kernel

end DegreeFourStarNinetyOne
