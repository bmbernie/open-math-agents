import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B84 : AdjMatrix 9 := paddedMatrix 9 66280090541026907210270
private def tag84 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 4, 1, 2, 3]), (101752, [0, 8, 6, 2, 4, 1, 3]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad84 : checkPaddedMatrix 9 3797551179 66280090541026907210270 = true := by decide +kernel
private theorem tagOK84 : checkTags B84 models tag84 = true := by decide +kernel
private theorem deg84 : degree B84 0 = 4 := by decide +kernel
private theorem score84 : evalTaggedGroups groups B84 tag84 = -336852565830691859044656 := by decide +kernel

theorem checked84 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 84))) < 0 := by
  change evalPreparedRows rows (matrix 9 3797551179) < 0
  have eq : B84 = matrix 9 3797551179 := paddedMatrix_eq pad84
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B84 tag84 deg84 modelsChecked tagOK84, score84]
  decide +kernel

private def B85 : AdjMatrix 9 := paddedMatrix 9 66297670548884862403102
private def tag85 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 5, 6, 1, 4]), (36066, [0, 7, 3, 5, 2, 4, 1]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 4, 6, 1, 3]), (36070, [0, 8, 2, 6, 1, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad85 : checkPaddedMatrix 9 3800178763 66297670548884862403102 = true := by decide +kernel
private theorem tagOK85 : checkTags B85 models tag85 = true := by decide +kernel
private theorem deg85 : degree B85 0 = 4 := by decide +kernel
private theorem score85 : evalTaggedGroups groups B85 tag85 = -336851830811489157147888 := by decide +kernel

theorem checked85 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 85))) < 0 := by
  change evalPreparedRows rows (matrix 9 3800178763) < 0
  have eq : B85 = matrix 9 3800178763 := paddedMatrix_eq pad85
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B85 tag85 deg85 modelsChecked tagOK85, score85]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B86 : AdjMatrix 9 := paddedMatrix 9 66297922543751497433630
private def tag86 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 4, 1, 2, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad86 : checkPaddedMatrix 9 3800631371 66297922543751497433630 = true := by decide +kernel
private theorem tagOK86 : checkTags B86 models tag86 = true := by decide +kernel
private theorem deg86 : degree B86 0 = 4 := by decide +kernel
private theorem score86 : evalTaggedGroups groups B86 tag86 = -2038047929644450185286416 := by decide +kernel

theorem checked86 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 86))) < 0 := by
  change evalPreparedRows rows (matrix 9 3800631371) < 0
  have eq : B86 = matrix 9 3800631371 := paddedMatrix_eq pad86
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B86 tag86 deg86 modelsChecked tagOK86, score86]
  decide +kernel

private def B87 : AdjMatrix 9 := paddedMatrix 9 66298031406410648388126
private def tag87 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (36216, [0, 5, 7, 4, 2, 3, 1]), (101752, [0, 8, 5, 3, 4, 1, 2]), (36216, [0, 6, 7, 4, 2, 3, 1]), (101752, [0, 8, 6, 3, 4, 1, 2]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad87 : checkPaddedMatrix 9 3800850507 66298031406410648388126 = true := by decide +kernel
private theorem tagOK87 : checkTags B87 models tag87 = true := by decide +kernel
private theorem deg87 : degree B87 0 = 4 := by decide +kernel
private theorem score87 : evalTaggedGroups groups B87 tag87 = -10604572112195027146764000 := by decide +kernel

theorem checked87 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 87))) < 0 := by
  change evalPreparedRows rows (matrix 9 3800850507) < 0
  have eq : B87 = matrix 9 3800850507 := paddedMatrix_eq pad87
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B87 tag87 deg87 modelsChecked tagOK87, score87]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B88 : AdjMatrix 9 := paddedMatrix 9 66298249261436979511838
private def tag88 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (36066, [0, 7, 3, 5, 2, 4, 1]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 4, 6, 1, 3]), (36070, [0, 8, 2, 6, 1, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad88 : checkPaddedMatrix 9 3801227339 66298249261436979511838 = true := by decide +kernel
private theorem tagOK88 : checkTags B88 models tag88 = true := by decide +kernel
private theorem deg88 : degree B88 0 = 4 := by decide +kernel
private theorem score88 : evalTaggedGroups groups B88 tag88 = -6912962617548622905153216 := by decide +kernel

theorem checked88 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 88))) < 0 := by
  change evalPreparedRows rows (matrix 9 3801227339) < 0
  have eq : B88 = matrix 9 3801227339 := paddedMatrix_eq pad88
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B88 tag88 deg88 modelsChecked tagOK88, score88]
  decide +kernel

private def B89 : AdjMatrix 9 := paddedMatrix 9 66298537285100650250782
private def tag89 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 4, 6, 7, 1, 3]), (101752, [0, 8, 6, 2, 4, 1, 3]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad89 : checkPaddedMatrix 9 3801745483 66298537285100650250782 = true := by decide +kernel
private theorem tagOK89 : checkTags B89 models tag89 = true := by decide +kernel
private theorem deg89 : degree B89 0 = 4 := by decide +kernel
private theorem score89 : evalTaggedGroups groups B89 tag89 = -336854993943982025259360 := by decide +kernel

theorem checked89 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 89))) < 0 := by
  change evalPreparedRows rows (matrix 9 3801745483) < 0
  have eq : B89 = matrix 9 3801745483 := paddedMatrix_eq pad89
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B89 tag89 deg89 modelsChecked tagOK89, score89]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B90 : AdjMatrix 9 := paddedMatrix 9 66298609342703261336094
private def tag90 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 4, 2, 3, 1]), (101752, [0, 8, 6, 3, 4, 1, 2]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad90 : checkPaddedMatrix 9 3801876555 66298609342703261336094 = true := by decide +kernel
private theorem tagOK90 : checkTags B90 models tag90 = true := by decide +kernel
private theorem deg90 : degree B90 0 = 4 := by decide +kernel
private theorem score90 : evalTaggedGroups groups B90 tag90 = -1455522434338481248225968 := by decide +kernel

theorem checked90 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 90))) < 0 := by
  change evalPreparedRows rows (matrix 9 3801876555) < 0
  have eq : B90 = matrix 9 3801876555 := paddedMatrix_eq pad90
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B90 tag90 deg90 modelsChecked tagOK90, score90]
  decide +kernel

private def B91 : AdjMatrix 9 := paddedMatrix 9 66316406092881746919966
private def tag91 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 2, 4, 1, 3]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 5, 6, 4, 2, 3, 1]), (101752, [0, 7, 5, 4, 3, 1, 2]), (101752, [0, 8, 5, 3, 4, 1, 2]), (36344, [0, 7, 6, 2, 4, 1, 3]), (101752, [0, 8, 6, 2, 4, 1, 3]), (481355, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad91 : checkPaddedMatrix 9 3804913739 66316406092881746919966 = true := by decide +kernel
private theorem tagOK91 : checkTags B91 models tag91 = true := by decide +kernel
private theorem deg91 : degree B91 0 = 4 := by decide +kernel
private theorem score91 : evalTaggedGroups groups B91 tag91 = -3162837044676369220017696 := by decide +kernel

theorem checked91 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 91))) < 0 := by
  change evalPreparedRows rows (matrix 9 3804913739) < 0
  have eq : B91 = matrix 9 3804913739 := paddedMatrix_eq pad91
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B91 tag91 deg91 modelsChecked tagOK91, score91]
  decide +kernel

end DegreeFourStarNinetyOne
