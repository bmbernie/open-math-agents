import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B420 : AdjMatrix 9 := paddedMatrix 9 406924368470341633638942
private def tag420 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36070, [0, 7, 4, 5, 1, 2, 3]), (36070, [0, 8, 4, 5, 1, 2, 3]), (101612, [0, 7, 6, 3, 1, 2, 4]), (101612, [0, 8, 6, 3, 1, 2, 4]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad420 : checkPaddedMatrix 9 23267131467 406924368470341633638942 = true := by decide +kernel
private theorem tagOK420 : checkTags B420 models tag420 = true := by decide +kernel
private theorem deg420 : degree B420 0 = 4 := by decide +kernel
private theorem score420 : evalTaggedGroups groups B420 tag420 = -336871023891017448531744 := by decide +kernel

theorem checked420 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 420))) < 0 := by
  change evalPreparedRows rows (matrix 9 23267131467) < 0
  have eq : B420 = matrix 9 23267131467 := paddedMatrix_eq pad420
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B420 tag420 deg420 modelsChecked tagOK420, score420]
  decide +kernel

private def B421 : AdjMatrix 9 := paddedMatrix 9 416386932944068130685470
private def tag421 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36066, [0, 7, 1, 5, 3, 4, 2]), (36066, [0, 8, 1, 5, 3, 4, 2]), (101740, [0, 7, 6, 1, 2, 3, 4]), (101740, [0, 8, 6, 1, 2, 3, 4]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad421 : checkPaddedMatrix 9 23807068235 416386932944068130685470 = true := by decide +kernel
private theorem tagOK421 : checkTags B421 models tag421 = true := by decide +kernel
private theorem deg421 : degree B421 0 = 4 := by decide +kernel
private theorem score421 : evalTaggedGroups groups B421 tag421 = -49863467789294151067832592 := by decide +kernel

theorem checked421 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 421))) < 0 := by
  change evalPreparedRows rows (matrix 9 23807068235) < 0
  have eq : B421 = matrix 9 23807068235 := paddedMatrix_eq pad421
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B421 tag421 deg421 modelsChecked tagOK421, score421]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B422 : AdjMatrix 9 := paddedMatrix 9 481704737206317594640926
private def tag422 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33955, [0, 1, 3, 5, 7, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 1, 4, 6, 7, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad422 : checkPaddedMatrix 9 27385143371 481704737206317594640926 = true := by decide +kernel
private theorem tagOK422 : checkTags B422 models tag422 = true := by decide +kernel
private theorem deg422 : degree B422 0 = 4 := by decide +kernel
private theorem score422 : evalTaggedGroups groups B422 tag422 = -336858104390251820309712 := by decide +kernel

theorem checked422 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 422))) < 0 := by
  change evalPreparedRows rows (matrix 9 27385143371) < 0
  have eq : B422 = matrix 9 27385143371 := paddedMatrix_eq pad422
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B422 tag422 deg422 modelsChecked tagOK422, score422]
  decide +kernel

private def B423 : AdjMatrix 9 := paddedMatrix 9 481704737489987299639838
private def tag423 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 1, 4, 5, 7, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 4, 6, 7, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad423 : checkPaddedMatrix 9 27385151563 481704737489987299639838 = true := by decide +kernel
private theorem tagOK423 : checkTags B423 models tag423 = true := by decide +kernel
private theorem deg423 : degree B423 0 = 4 := by decide +kernel
private theorem score423 : evalTaggedGroups groups B423 tag423 = -336852748455588112811328 := by decide +kernel

theorem checked423 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 423))) < 0 := by
  change evalPreparedRows rows (matrix 9 27385151563) < 0
  have eq : B423 = matrix 9 27385151563 := paddedMatrix_eq pad423
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B423 tag423 deg423 modelsChecked tagOK423, score423]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B424 : AdjMatrix 9 := paddedMatrix 9 481741630694465047298590
private def tag424 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad424 : checkPaddedMatrix 9 27393531979 481741630694465047298590 = true := by decide +kernel
private theorem tagOK424 : checkTags B424 models tag424 = true := by decide +kernel
private theorem deg424 : degree B424 0 = 4 := by decide +kernel
private theorem score424 : evalTaggedGroups groups B424 tag424 = -336852597147332423795568 := by decide +kernel

theorem checked424 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 424))) < 0 := by
  change evalPreparedRows rows (matrix 9 27393531979) < 0
  have eq : B424 = matrix 9 27393531979 := paddedMatrix_eq pad424
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B424 tag424 deg424 modelsChecked tagOK424, score424]
  decide +kernel

private def B425 : AdjMatrix 9 := paddedMatrix 9 481741630978134752297502
private def tag425 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad425 : checkPaddedMatrix 9 27393540171 481741630978134752297502 = true := by decide +kernel
private theorem tagOK425 : checkTags B425 models tag425 = true := by decide +kernel
private theorem deg425 : degree B425 0 = 4 := by decide +kernel
private theorem score425 : evalTaggedGroups groups B425 tag425 = -336844382645903599774224 := by decide +kernel

theorem checked425 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 425))) < 0 := by
  change evalPreparedRows rows (matrix 9 27393540171) < 0
  have eq : B425 = matrix 9 27393540171 := paddedMatrix_eq pad425
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B425 tag425 deg425 modelsChecked tagOK425, score425]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B426 : AdjMatrix 9 := paddedMatrix 9 481759933318978370667038
private def tag426 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad426 : checkPaddedMatrix 9 27397464139 481759933318978370667038 = true := by decide +kernel
private theorem tagOK426 : checkTags B426 models tag426 = true := by decide +kernel
private theorem deg426 : degree B426 0 = 4 := by decide +kernel
private theorem score426 : evalTaggedGroups groups B426 tag426 = -336864966674149692370224 := by decide +kernel

theorem checked426 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 426))) < 0 := by
  change evalPreparedRows rows (matrix 9 27397464139) < 0
  have eq : B426 = matrix 9 27397464139 := paddedMatrix_eq pad426
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B426 tag426 deg426 modelsChecked tagOK426, score426]
  decide +kernel

private def B427 : AdjMatrix 9 := paddedMatrix 9 481759933602648075665950
private def tag427 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36076, [0, 8, 6, 3, 1, 2, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad427 : checkPaddedMatrix 9 27397472331 481759933602648075665950 = true := by decide +kernel
private theorem tagOK427 : checkTags B427 models tag427 = true := by decide +kernel
private theorem deg427 : degree B427 0 = 4 := by decide +kernel
private theorem score427 : evalTaggedGroups groups B427 tag427 = -336864754783994746817376 := by decide +kernel

theorem checked427 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 427))) < 0 := by
  change evalPreparedRows rows (matrix 9 27397472331) < 0
  have eq : B427 = matrix 9 27397472331 := paddedMatrix_eq pad427
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B427 tag427 deg427 modelsChecked tagOK427, score427]
  decide +kernel

end DegreeFourStarNinetyOne
