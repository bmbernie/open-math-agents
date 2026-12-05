import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B444 : AdjMatrix 9 := paddedMatrix 9 492055671261981525148190
private def tag444 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 2, 7, 1, 3, 4]), (1101, [0, 3, 8, 1, 2, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 2, 4, 1, 3]), (34028, [0, 5, 8, 3, 4, 1, 2]), (34028, [0, 6, 7, 2, 4, 1, 3]), (34028, [0, 6, 8, 3, 4, 1, 2]), (33955, [0, 2, 3, 8, 7, 1, 4])]
  | _ => []

private theorem pad444 : checkPaddedMatrix 9 28127543371 492055671261981525148190 = true := by decide +kernel
private theorem tagOK444 : checkTags B444 models tag444 = true := by decide +kernel
private theorem deg444 : degree B444 0 = 4 := by decide +kernel
private theorem score444 : evalTaggedGroups groups B444 tag444 = -336863991969138180494592 := by decide +kernel

theorem checked444 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 444))) < 0 := by
  change evalPreparedRows rows (matrix 9 28127543371) < 0
  have eq : B444 = matrix 9 28127543371 := paddedMatrix_eq pad444
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B444 tag444 deg444 modelsChecked tagOK444, score444]
  decide +kernel

private def B445 : AdjMatrix 9 := paddedMatrix 9 511000477425698448146974
private def tag445 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 1, 3, 2]), (36076, [0, 8, 5, 4, 2, 3, 1]), (36076, [0, 7, 6, 4, 1, 3, 2]), (36076, [0, 8, 6, 4, 2, 3, 1]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad445 : checkPaddedMatrix 9 29213868107 511000477425698448146974 = true := by decide +kernel
private theorem tagOK445 : checkTags B445 models tag445 = true := by decide +kernel
private theorem deg445 : degree B445 0 = 4 := by decide +kernel
private theorem score445 : evalTaggedGroups groups B445 tag445 = -336851405961357769867008 := by decide +kernel

theorem checked445 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 445))) < 0 := by
  change evalPreparedRows rows (matrix 9 29213868107) < 0
  have eq : B445 = matrix 9 29213868107 := paddedMatrix_eq pad445
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B445 tag445 deg445 modelsChecked tagOK445, score445]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B446 : AdjMatrix 9 := paddedMatrix 9 511018924169772191187486
private def tag446 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36076, [0, 7, 5, 4, 2, 3, 1]), (36076, [0, 8, 5, 4, 2, 3, 1]), (36076, [0, 7, 6, 4, 2, 3, 1]), (36076, [0, 8, 6, 4, 2, 3, 1]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad446 : checkPaddedMatrix 9 29218062411 511018924169772191187486 = true := by decide +kernel
private theorem tagOK446 : checkTags B446 models tag446 = true := by decide +kernel
private theorem deg446 : degree B446 0 = 4 := by decide +kernel
private theorem score446 : evalTaggedGroups groups B446 tag446 = -38825389576950869795133312 := by decide +kernel

theorem checked446 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 446))) < 0 := by
  change evalPreparedRows rows (matrix 9 29218062411) < 0
  have eq : B446 = matrix 9 29218062411 := paddedMatrix_eq pad446
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B446 tag446 deg446 modelsChecked tagOK446, score446]
  decide +kernel

private def B447 : AdjMatrix 9 := paddedMatrix 9 519483669352978821087774
private def tag447 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 1, 7, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 1, 4, 5, 7, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 4, 6, 7, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (36070, [0, 8, 1, 7, 2, 3, 4])]
  | _ => []

private theorem pad447 : checkPaddedMatrix 9 29532635211 519483669352978821087774 = true := by decide +kernel
private theorem tagOK447 : checkTags B447 models tag447 = true := by decide +kernel
private theorem deg447 : degree B447 0 = 4 := by decide +kernel
private theorem score447 : evalTaggedGroups groups B447 tag447 = -24582802983444862132899456 := by decide +kernel

theorem checked447 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 447))) < 0 := by
  change evalPreparedRows rows (matrix 9 29532635211) < 0
  have eq : B447 = matrix 9 29532635211 := paddedMatrix_eq pad447
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B447 tag447 deg447 modelsChecked tagOK447, score447]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B448 : AdjMatrix 9 := paddedMatrix 9 519520562841126273745438
private def tag448 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad448 : checkPaddedMatrix 9 29541023819 519520562841126273745438 = true := by decide +kernel
private theorem tagOK448 : checkTags B448 models tag448 = true := by decide +kernel
private theorem deg448 : degree B448 0 = 4 := by decide +kernel
private theorem score448 : evalTaggedGroups groups B448 tag448 = -18727699056751497009396384 := by decide +kernel

theorem checked448 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 448))) < 0 := by
  change evalPreparedRows rows (matrix 9 29541023819) < 0
  have eq : B448 = matrix 9 29541023819 := paddedMatrix_eq pad448
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B448 tag448 deg448 modelsChecked tagOK448, score448]
  decide +kernel

private def B449 : AdjMatrix 9 := paddedMatrix 9 519631243314364590522910
private def tag449 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 4, 7, 1, 6, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad449 : checkPaddedMatrix 9 29566189643 519631243314364590522910 = true := by decide +kernel
private theorem tagOK449 : checkTags B449 models tag449 = true := by decide +kernel
private theorem deg449 : degree B449 0 = 4 := by decide +kernel
private theorem score449 : evalTaggedGroups groups B449 tag449 = -28302853156803568546891488 := by decide +kernel

theorem checked449 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 449))) < 0 := by
  change evalPreparedRows rows (matrix 9 29566189643) < 0
  have eq : B449 = matrix 9 29566189643 := paddedMatrix_eq pad449
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B449 tag449 deg449 modelsChecked tagOK449, score449]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B450 : AdjMatrix 9 := paddedMatrix 9 519668136802512043180574
private def tag450 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36070, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36070, [0, 7, 4, 6, 1, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (481355, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad450 : checkPaddedMatrix 9 29574578251 519668136802512043180574 = true := by decide +kernel
private theorem tagOK450 : checkTags B450 models tag450 = true := by decide +kernel
private theorem deg450 : degree B450 0 = 4 := by decide +kernel
private theorem score450 : evalTaggedGroups groups B450 tag450 = -5612503170557889281098656 := by decide +kernel

theorem checked450 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 450))) < 0 := by
  change evalPreparedRows rows (matrix 9 29574578251) < 0
  have eq : B450 = matrix 9 29574578251 := paddedMatrix_eq pad450
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B450 tag450 deg450 modelsChecked tagOK450, score450]
  decide +kernel

private def B451 : AdjMatrix 9 := paddedMatrix 9 519778821761757801284126
private def tag451 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 1, 7, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 1, 4, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 4, 6, 7, 2, 3]), (101612, [0, 8, 6, 4, 1, 2, 3]), (36070, [0, 8, 1, 7, 2, 3, 4])]
  | _ => []

private theorem pad451 : checkPaddedMatrix 9 29599744075 519778821761757801284126 = true := by decide +kernel
private theorem tagOK451 : checkTags B451 models tag451 = true := by decide +kernel
private theorem deg451 : degree B451 0 = 4 := by decide +kernel
private theorem score451 : evalTaggedGroups groups B451 tag451 = -336861888319172567673072 := by decide +kernel

theorem checked451 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 451))) < 0 := by
  change evalPreparedRows rows (matrix 9 29599744075) < 0
  have eq : B451 = matrix 9 29599744075 := paddedMatrix_eq pad451
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B451 tag451 deg451 modelsChecked tagOK451, score451]
  decide +kernel

end DegreeFourStarNinetyOne
