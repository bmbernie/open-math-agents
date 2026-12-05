import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B452 : AdjMatrix 9 := paddedMatrix 9 519815715249905253941790
private def tag452 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad452 : checkPaddedMatrix 9 29608132683 519815715249905253941790 = true := by decide +kernel
private theorem tagOK452 : checkTags B452 models tag452 = true := by decide +kernel
private theorem deg452 : degree B452 0 = 4 := by decide +kernel
private theorem score452 : evalTaggedGroups groups B452 tag452 = -595199791097902933122384 := by decide +kernel

theorem checked452 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 452))) < 0 := by
  change evalPreparedRows rows (matrix 9 29608132683) < 0
  have eq : B452 = matrix 9 29608132683 := paddedMatrix_eq pad452
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B452 tag452 deg452 modelsChecked tagOK452, score452]
  decide +kernel

private def B453 : AdjMatrix 9 := paddedMatrix 9 520371423415125720629790
private def tag453 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 1, 7, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 1, 4, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 6, 7, 1, 4, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (36070, [0, 8, 1, 7, 2, 3, 4])]
  | _ => []

private theorem pad453 : checkPaddedMatrix 9 29733961803 520371423415125720629790 = true := by decide +kernel
private theorem tagOK453 : checkTags B453 models tag453 = true := by decide +kernel
private theorem deg453 : degree B453 0 = 4 := by decide +kernel
private theorem score453 : evalTaggedGroups groups B453 tag453 = -336863556526176450537552 := by decide +kernel

theorem checked453 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 453))) < 0 := by
  change evalPreparedRows rows (matrix 9 29733961803) < 0
  have eq : B453 = matrix 9 29733961803 := paddedMatrix_eq pad453
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B453 tag453 deg453 modelsChecked tagOK453, score453]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B454 : AdjMatrix 9 := paddedMatrix 9 520408316903273173287454
private def tag454 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36076, [0, 7, 6, 4, 1, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad454 : checkPaddedMatrix 9 29742350411 520408316903273173287454 = true := by decide +kernel
private theorem tagOK454 : checkTags B454 models tag454 = true := by decide +kernel
private theorem deg454 : degree B454 0 = 4 := by decide +kernel
private theorem score454 : evalTaggedGroups groups B454 tag454 = -19005547706936354650136976 := by decide +kernel

theorem checked454 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 454))) < 0 := by
  change evalPreparedRows rows (matrix 9 29742350411) < 0
  have eq : B454 = matrix 9 29742350411 := paddedMatrix_eq pad454
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B454 tag454 deg454 modelsChecked tagOK454, score454]
  decide +kernel

private def B455 : AdjMatrix 9 := paddedMatrix 9 520482103879585191363102
private def tag455 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (101612, [0, 7, 5, 4, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (101612, [0, 7, 6, 4, 1, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (473163, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad455 : checkPaddedMatrix 9 29759127627 520482103879585191363102 = true := by decide +kernel
private theorem tagOK455 : checkTags B455 models tag455 = true := by decide +kernel
private theorem deg455 : degree B455 0 = 4 := by decide +kernel
private theorem score455 : evalTaggedGroups groups B455 tag455 = -19370612739580323813177984 := by decide +kernel

theorem checked455 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 455))) < 0 := by
  change evalPreparedRows rows (matrix 9 29759127627) < 0
  have eq : B455 = matrix 9 29759127627 := paddedMatrix_eq pad455
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B455 tag455 deg455 modelsChecked tagOK455, score455]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B456 : AdjMatrix 9 := paddedMatrix 9 529945139212487592509982
private def tag456 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (34028, [0, 7, 5, 3, 4, 1, 2]), (34028, [0, 8, 5, 3, 4, 1, 2]), (34028, [0, 7, 6, 3, 4, 1, 2]), (34028, [0, 8, 6, 3, 4, 1, 2]), (33877, [0, 4, 7, 8, 1, 2, 3])]
  | _ => []

private theorem pad456 : checkPaddedMatrix 9 30299922507 529945139212487592509982 = true := by decide +kernel
private theorem tagOK456 : checkTags B456 models tag456 = true := by decide +kernel
private theorem deg456 : degree B456 0 = 4 := by decide +kernel
private theorem score456 : evalTaggedGroups groups B456 tag456 = -17801797586226971223117312 := by decide +kernel

theorem checked456 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 456))) < 0 := by
  change evalPreparedRows rows (matrix 9 30299922507) < 0
  have eq : B456 = matrix 9 30299922507 := paddedMatrix_eq pad456
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B456 tag456 deg456 modelsChecked tagOK456, score456]
  decide +kernel

private def B457 : AdjMatrix 9 := paddedMatrix 9 567797821952612509205022
private def tag457 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(34227, [0, 1, 2, 5, 6, 3, 4]), (101740, [0, 7, 5, 1, 2, 3, 4]), (101740, [0, 8, 5, 1, 2, 3, 4]), (101740, [0, 7, 6, 1, 2, 3, 4]), (101740, [0, 8, 6, 1, 2, 3, 4]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad457 : checkPaddedMatrix 9 32464115787 567797821952612509205022 = true := by decide +kernel
private theorem tagOK457 : checkTags B457 models tag457 = true := by decide +kernel
private theorem deg457 : degree B457 0 = 4 := by decide +kernel
private theorem score457 : evalTaggedGroups groups B457 tag457 = -40477232120266211805080064 := by decide +kernel

theorem checked457 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 457))) < 0 := by
  change evalPreparedRows rows (matrix 9 32464115787) < 0
  have eq : B457 = matrix 9 32464115787 := paddedMatrix_eq pad457
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B457 tag457 deg457 modelsChecked tagOK457, score457]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B458 : AdjMatrix 9 := paddedMatrix 9 625861277622028323783198
private def tag458 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 2, 8, 1, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33877, [0, 4, 5, 7, 1, 2, 3]), (33955, [0, 2, 4, 5, 8, 1, 3]), (33955, [0, 3, 4, 7, 6, 1, 2]), (33955, [0, 2, 3, 6, 8, 1, 4]), (34028, [0, 7, 8, 2, 4, 1, 3])]
  | _ => []

private theorem pad458 : checkPaddedMatrix 9 35467313227 625861277622028323783198 = true := by decide +kernel
private theorem tagOK458 : checkTags B458 models tag458 = true := by decide +kernel
private theorem deg458 : degree B458 0 = 4 := by decide +kernel
private theorem score458 : evalTaggedGroups groups B458 tag458 = -336853300035108796784064 := by decide +kernel

theorem checked458 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 458))) < 0 := by
  change evalPreparedRows rows (matrix 9 35467313227) < 0
  have eq : B458 = matrix 9 35467313227 := paddedMatrix_eq pad458
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B458 tag458 deg458 modelsChecked tagOK458, score458]
  decide +kernel

private def B459 : AdjMatrix 9 := paddedMatrix 9 635379941683657164849694
private def tag459 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 3, 5, 1, 2]), (36066, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 4, 7, 3, 6, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (101740, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad459 : checkPaddedMatrix 9 36021223499 635379941683657164849694 = true := by decide +kernel
private theorem tagOK459 : checkTags B459 models tag459 = true := by decide +kernel
private theorem deg459 : degree B459 0 = 4 := by decide +kernel
private theorem score459 : evalTaggedGroups groups B459 tag459 = -336856424867323760431296 := by decide +kernel

theorem checked459 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 459))) < 0 := by
  change evalPreparedRows rows (matrix 9 36021223499) < 0
  have eq : B459 = matrix 9 36021223499 := paddedMatrix_eq pad459
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B459 tag459 deg459 modelsChecked tagOK459, score459]
  decide +kernel

end DegreeFourStarNinetyOne
