import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B124 : AdjMatrix 9 := paddedMatrix 9 67056369451322313212446
private def tag124 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36076, [0, 7, 6, 3, 1, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad124 : checkPaddedMatrix 9 3972276299 67056369451322313212446 = true := by decide +kernel
private theorem tagOK124 : checkTags B124 models tag124 = true := by decide +kernel
private theorem deg124 : degree B124 0 = 4 := by decide +kernel
private theorem score124 : evalTaggedGroups groups B124 tag124 = -336854886349545944374896 := by decide +kernel

theorem checked124 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 124))) < 0 := by
  change evalPreparedRows rows (matrix 9 3972276299) < 0
  have eq : B124 = matrix 9 3972276299 := paddedMatrix_eq pad124
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B124 tag124 deg124 modelsChecked tagOK124, score124]
  decide +kernel

private def B125 : AdjMatrix 9 := paddedMatrix 9 67056657686096511435294
private def tag125 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 3, 6, 4, 5, 1, 2]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101752, [0, 8, 6, 3, 4, 1, 2]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad125 : checkPaddedMatrix 9 3972800587 67056657686096511435294 = true := by decide +kernel
private theorem tagOK125 : checkTags B125 models tag125 = true := by decide +kernel
private theorem deg125 : degree B125 0 = 4 := by decide +kernel
private theorem score125 : evalTaggedGroups groups B125 tag125 = -336852521335630020906504 := by decide +kernel

theorem checked125 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 125))) < 0 := by
  change evalPreparedRows rows (matrix 9 3972800587) < 0
  have eq : B125 = matrix 9 3972800587 := paddedMatrix_eq pad125
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B125 tag125 deg125 modelsChecked tagOK125, score125]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B126 : AdjMatrix 9 := paddedMatrix 9 67056658251245488112158
private def tag126 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (101740, [0, 5, 7, 1, 2, 3, 4]), (101752, [0, 8, 5, 3, 4, 1, 2]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101752, [0, 8, 6, 3, 4, 1, 2]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad126 : checkPaddedMatrix 9 3972816971 67056658251245488112158 = true := by decide +kernel
private theorem tagOK126 : checkTags B126 models tag126 = true := by decide +kernel
private theorem deg126 : degree B126 0 = 4 := by decide +kernel
private theorem score126 : evalTaggedGroups groups B126 tag126 = -12245139906152684700422736 := by decide +kernel

theorem checked126 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 126))) < 0 := by
  change evalPreparedRows rows (matrix 9 3972816971) < 0
  have eq : B126 = matrix 9 3972816971 := paddedMatrix_eq pad126
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B126 tag126 deg126 modelsChecked tagOK126, score126]
  decide +kernel

private def B127 : AdjMatrix 9 := paddedMatrix 9 67167049783818855055902
private def tag127 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (36076, [0, 7, 5, 2, 1, 4, 3]), (36070, [0, 8, 2, 5, 1, 3, 4]), (36076, [0, 7, 6, 3, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad127 : checkPaddedMatrix 9 3997438027 67167049783818855055902 = true := by decide +kernel
private theorem tagOK127 : checkTags B127 models tag127 = true := by decide +kernel
private theorem deg127 : degree B127 0 = 4 := by decide +kernel
private theorem score127 : evalTaggedGroups groups B127 tag127 = -10293688679462584485234912 := by decide +kernel

theorem checked127 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 127))) < 0 := by
  change evalPreparedRows rows (matrix 9 3997438027) < 0
  have eq : B127 = matrix 9 3997438027 := paddedMatrix_eq pad127
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B127 tag127 deg127 modelsChecked tagOK127, score127]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B128 : AdjMatrix 9 := paddedMatrix 9 67167049924560629989918
private def tag128 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (36076, [0, 7, 5, 3, 1, 4, 2]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36076, [0, 7, 6, 3, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad128 : checkPaddedMatrix 9 3997442123 67167049924560629989918 = true := by decide +kernel
private theorem tagOK128 : checkTags B128 models tag128 = true := by decide +kernel
private theorem deg128 : degree B128 0 = 4 := by decide +kernel
private theorem score128 : evalTaggedGroups groups B128 tag128 = -336859926302923782553152 := by decide +kernel

theorem checked128 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 128))) < 0 := by
  change evalPreparedRows rows (matrix 9 3997442123) < 0
  have eq : B128 = matrix 9 3997442123 := paddedMatrix_eq pad128
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B128 tag128 deg128 modelsChecked tagOK128, score128]
  decide +kernel

private def B129 : AdjMatrix 9 := paddedMatrix 9 75631722847850180395550
private def tag129 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33955, [0, 1, 4, 8, 5, 2, 3]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33955, [0, 2, 4, 8, 6, 1, 3]), (33955, [0, 3, 4, 8, 7, 1, 2])]
  | _ => []

private theorem pad129 : checkPaddedMatrix 9 4311877707 75631722847850180395550 = true := by decide +kernel
private theorem tagOK129 : checkTags B129 models tag129 = true := by decide +kernel
private theorem deg129 : degree B129 0 = 4 := by decide +kernel
private theorem score129 : evalTaggedGroups groups B129 tag129 = -336845670228185812894080 := by decide +kernel

theorem checked129 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 129))) < 0 := by
  change evalPreparedRows rows (matrix 9 4311877707) < 0
  have eq : B129 = matrix 9 4311877707 := paddedMatrix_eq pad129
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B129 tag129 deg129 modelsChecked tagOK129, score129]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B130 : AdjMatrix 9 := paddedMatrix 9 75705582101637070324254
private def tag130 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33955, [0, 3, 4, 7, 5, 1, 2]), (33955, [0, 3, 4, 8, 5, 1, 2]), (33955, [0, 3, 4, 7, 6, 1, 2]), (33955, [0, 3, 4, 8, 6, 1, 2]), (33877, [0, 4, 7, 8, 1, 2, 3])]
  | _ => []

private theorem pad130 : checkPaddedMatrix 9 4328792139 75705582101637070324254 = true := by decide +kernel
private theorem tagOK130 : checkTags B130 models tag130 = true := by decide +kernel
private theorem deg130 : degree B130 0 = 4 := by decide +kernel
private theorem score130 : evalTaggedGroups groups B130 tag130 = -336842416944706122140544 := by decide +kernel

theorem checked130 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 130))) < 0 := by
  change evalPreparedRows rows (matrix 9 4328792139) < 0
  have eq : B130 = matrix 9 4328792139 := paddedMatrix_eq pad130
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B130 tag130 deg130 modelsChecked tagOK130, score130]
  decide +kernel

private def B131 : AdjMatrix 9 := paddedMatrix 9 75705726504884307755550
private def tag131 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (33877, [0, 4, 5, 8, 1, 2, 3]), (33877, [0, 4, 6, 7, 1, 2, 3]), (33877, [0, 4, 6, 8, 1, 2, 3]), (33877, [0, 4, 7, 8, 1, 2, 3])]
  | _ => []

private theorem pad131 : checkPaddedMatrix 9 4329062475 75705726504884307755550 = true := by decide +kernel
private theorem tagOK131 : checkTags B131 models tag131 = true := by decide +kernel
private theorem deg131 : degree B131 0 = 4 := by decide +kernel
private theorem score131 : evalTaggedGroups groups B131 tag131 = -336842472602813129251200 := by decide +kernel

theorem checked131 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 131))) < 0 := by
  change evalPreparedRows rows (matrix 9 4329062475) < 0
  have eq : B131 = matrix 9 4329062475 := paddedMatrix_eq pad131
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B131 tag131 deg131 modelsChecked tagOK131, score131]
  decide +kernel

end DegreeFourStarNinetyOne
