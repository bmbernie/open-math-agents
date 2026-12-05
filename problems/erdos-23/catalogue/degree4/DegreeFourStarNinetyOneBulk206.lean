import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B412 : AdjMatrix 9 := paddedMatrix 9 359608035301965309411870
private def tag412 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 2, 3, 1]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36076, [0, 7, 6, 4, 2, 3, 1]), (36076, [0, 8, 6, 4, 2, 3, 1]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad412 : checkPaddedMatrix 9 20561018955 359608035301965309411870 = true := by decide +kernel
private theorem tagOK412 : checkTags B412 models tag412 = true := by decide +kernel
private theorem deg412 : degree B412 0 = 4 := by decide +kernel
private theorem score412 : evalTaggedGroups groups B412 tag412 = -336849400890310883779872 := by decide +kernel

theorem checked412 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 412))) < 0 := by
  change evalPreparedRows rows (matrix 9 20561018955) < 0
  have eq : B412 = matrix 9 20561018955 := paddedMatrix_eq pad412
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B412 tag412 deg412 modelsChecked tagOK412, score412]
  decide +kernel

private def B413 : AdjMatrix 9 := paddedMatrix 9 378236801100091771585054
private def tag413 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (1101, [0, 4, 8, 1, 2, 3])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (34028, [0, 7, 5, 3, 4, 1, 2]), (33955, [0, 3, 4, 8, 5, 1, 2]), (33955, [0, 3, 4, 7, 6, 1, 2]), (34028, [0, 8, 6, 3, 4, 1, 2]), (33877, [0, 4, 7, 8, 1, 2, 3])]
  | _ => []

private theorem pad413 : checkPaddedMatrix 9 21575770187 378236801100091771585054 = true := by decide +kernel
private theorem tagOK413 : checkTags B413 models tag413 = true := by decide +kernel
private theorem deg413 : degree B413 0 = 4 := by decide +kernel
private theorem score413 : evalTaggedGroups groups B413 tag413 = -336854937326229367501824 := by decide +kernel

theorem checked413 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 413))) < 0 := by
  change evalPreparedRows rows (matrix 9 21575770187) < 0
  have eq : B413 = matrix 9 21575770187 := paddedMatrix_eq pad413
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B413 tag413 deg413 modelsChecked tagOK413, score413]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B414 : AdjMatrix 9 := paddedMatrix 9 387998080613529355239966
private def tag414 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 4, 2, 3])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 4, 5, 2, 3]), (33965, [0, 1, 8, 4, 5, 2, 3]), (101740, [0, 6, 7, 1, 4, 2, 3]), (101740, [0, 6, 8, 1, 4, 2, 3]), (34227, [0, 1, 4, 7, 8, 2, 3])]
  | _ => []

private theorem pad414 : checkPaddedMatrix 9 22185117771 387998080613529355239966 = true := by decide +kernel
private theorem tagOK414 : checkTags B414 models tag414 = true := by decide +kernel
private theorem deg414 : degree B414 0 = 4 := by decide +kernel
private theorem score414 : evalTaggedGroups groups B414 tag414 = -18845484495363881071920864 := by decide +kernel

theorem checked414 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 414))) < 0 := by
  change evalPreparedRows rows (matrix 9 22185117771) < 0
  have eq : B414 = matrix 9 22185117771 := paddedMatrix_eq pad414
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B414 tag414 deg414 modelsChecked tagOK414, score414]
  decide +kernel

private def B415 : AdjMatrix 9 := paddedMatrix 9 397442163303902773314078
private def tag415 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36076, [0, 7, 6, 3, 1, 4, 2]), (36076, [0, 8, 6, 3, 2, 4, 1]), (36216, [0, 8, 7, 4, 1, 2, 3])]
  | _ => []

private theorem pad415 : checkPaddedMatrix 9 22720823371 397442163303902773314078 = true := by decide +kernel
private theorem tagOK415 : checkTags B415 models tag415 = true := by decide +kernel
private theorem deg415 : degree B415 0 = 4 := by decide +kernel
private theorem score415 : evalTaggedGroups groups B415 tag415 = -336865942789304297505552 := by decide +kernel

theorem checked415 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 415))) < 0 := by
  change evalPreparedRows rows (matrix 9 22720823371) < 0
  have eq : B415 = matrix 9 22720823371 := paddedMatrix_eq pad415
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B415 tag415 deg415 modelsChecked tagOK415, score415]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B416 : AdjMatrix 9 := paddedMatrix 9 397442742016454890422814
private def tag416 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36076, [0, 7, 6, 3, 1, 4, 2]), (36076, [0, 8, 6, 3, 2, 4, 1]), (36216, [0, 8, 7, 4, 1, 2, 3])]
  | _ => []

private theorem pad416 : checkPaddedMatrix 9 22721871947 397442742016454890422814 = true := by decide +kernel
private theorem tagOK416 : checkTags B416 models tag416 = true := by decide +kernel
private theorem deg416 : degree B416 0 = 4 := by decide +kernel
private theorem score416 : evalTaggedGroups groups B416 tag416 = -336860498728469813441040 := by decide +kernel

theorem checked416 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 416))) < 0 := by
  change evalPreparedRows rows (matrix 9 22721871947) < 0
  have eq : B416 = matrix 9 22721871947 := paddedMatrix_eq pad416
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B416 tag416 deg416 modelsChecked tagOK416, score416]
  decide +kernel

private def B417 : AdjMatrix 9 := paddedMatrix 9 397460610047976516354590
private def tag417 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 2, 5, 1, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36076, [0, 7, 6, 3, 2, 4, 1]), (36076, [0, 8, 6, 3, 2, 4, 1]), (34227, [0, 2, 4, 7, 8, 1, 3])]
  | _ => []

private theorem pad417 : checkPaddedMatrix 9 22725017675 397460610047976516354590 = true := by decide +kernel
private theorem tagOK417 : checkTags B417 models tag417 = true := by decide +kernel
private theorem deg417 : degree B417 0 = 4 := by decide +kernel
private theorem score417 : evalTaggedGroups groups B417 tag417 = -336854421053350585375968 := by decide +kernel

theorem checked417 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 417))) < 0 := by
  change evalPreparedRows rows (matrix 9 22725017675) < 0
  have eq : B417 = matrix 9 22725017675 := paddedMatrix_eq pad417
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B417 tag417 deg417 modelsChecked tagOK417, score417]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B418 : AdjMatrix 9 := paddedMatrix 9 397461188760528633463326
private def tag418 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 2, 5, 1, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36076, [0, 7, 6, 3, 2, 4, 1]), (36076, [0, 8, 6, 3, 2, 4, 1]), (34227, [0, 2, 4, 7, 8, 1, 3])]
  | _ => []

private theorem pad418 : checkPaddedMatrix 9 22726066251 397461188760528633463326 = true := by decide +kernel
private theorem tagOK418 : checkTags B418 models tag418 = true := by decide +kernel
private theorem deg418 : degree B418 0 = 4 := by decide +kernel
private theorem score418 : evalTaggedGroups groups B418 tag418 = -336864137301564853123872 := by decide +kernel

theorem checked418 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 418))) < 0 := by
  change evalPreparedRows rows (matrix 9 22726066251) < 0
  have eq : B418 = matrix 9 22726066251 := paddedMatrix_eq pad418
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B418 tag418 deg418 modelsChecked tagOK418, score418]
  decide +kernel

private def B419 : AdjMatrix 9 := paddedMatrix 9 406923789757789516530206
private def tag419 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36070, [0, 7, 4, 5, 1, 2, 3]), (36070, [0, 8, 4, 5, 1, 2, 3]), (101612, [0, 7, 6, 3, 1, 2, 4]), (101612, [0, 8, 6, 3, 1, 2, 4]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad419 : checkPaddedMatrix 9 23266082891 406923789757789516530206 = true := by decide +kernel
private theorem tagOK419 : checkTags B419 models tag419 = true := by decide +kernel
private theorem deg419 : degree B419 0 = 4 := by decide +kernel
private theorem score419 : evalTaggedGroups groups B419 tag419 = -4343942793214962998813952 := by decide +kernel

theorem checked419 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 419))) < 0 := by
  change evalPreparedRows rows (matrix 9 23266082891) < 0
  have eq : B419 = matrix 9 23266082891 := paddedMatrix_eq pad419
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B419 tag419 deg419 modelsChecked tagOK419, score419]
  decide +kernel

end DegreeFourStarNinetyOne
