import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B100 : AdjMatrix 9 := paddedMatrix 9 66463767797954393866782
private def tag100 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 3, 6, 1, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad100 : checkPaddedMatrix 9 3838058571 66463767797954393866782 = true := by decide +kernel
private theorem tagOK100 : checkTags B100 models tag100 = true := by decide +kernel
private theorem deg100 : degree B100 0 = 4 := by decide +kernel
private theorem score100 : evalTaggedGroups groups B100 tag100 = -336854149126024232704608 := by decide +kernel

theorem checked100 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 100))) < 0 := by
  change evalPreparedRows rows (matrix 9 3838058571) < 0
  have eq : B100 = matrix 9 3838058571 := paddedMatrix_eq pad100
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B100 tag100 deg100 modelsChecked tagOK100, score100]
  decide +kernel

private def B101 : AdjMatrix 9 := paddedMatrix 9 66463947946328945295902
private def tag101 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 4, 2]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad101 : checkPaddedMatrix 9 3838386251 66463947946328945295902 = true := by decide +kernel
private theorem tagOK101 : checkTags B101 models tag101 = true := by decide +kernel
private theorem deg101 : degree B101 0 = 4 := by decide +kernel
private theorem score101 : evalTaggedGroups groups B101 tag101 = -336853566131889545507520 := by decide +kernel

theorem checked101 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 101))) < 0 := by
  change evalPreparedRows rows (matrix 9 3838386251) < 0
  have eq : B101 = matrix 9 3838386251 := paddedMatrix_eq pad101
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B101 tag101 deg101 modelsChecked tagOK101, score101]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B102 : AdjMatrix 9 := paddedMatrix 9 66463948511477921972766
private def tag102 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 5, 6, 4, 1, 3, 2]), (101740, [0, 5, 7, 1, 2, 3, 4]), (101752, [0, 8, 5, 3, 4, 1, 2]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad102 : checkPaddedMatrix 9 3838402635 66463948511477921972766 = true := by decide +kernel
private theorem tagOK102 : checkTags B102 models tag102 = true := by decide +kernel
private theorem deg102 : degree B102 0 = 4 := by decide +kernel
private theorem score102 : evalTaggedGroups groups B102 tag102 = -6415208093482530320740608 := by decide +kernel

theorem checked102 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 102))) < 0 := by
  change evalPreparedRows rows (matrix 9 3838402635) < 0
  have eq : B102 = matrix 9 3838402635 := paddedMatrix_eq pad102
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B102 tag102 deg102 modelsChecked tagOK102, score102]
  decide +kernel

private def B103 : AdjMatrix 9 := paddedMatrix 9 66464274452903899890206
private def tag103 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 1, 6, 3, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad103 : checkPaddedMatrix 9 3838976075 66464274452903899890206 = true := by decide +kernel
private theorem tagOK103 : checkTags B103 models tag103 = true := by decide +kernel
private theorem deg103 : degree B103 0 = 4 := by decide +kernel
private theorem score103 : evalTaggedGroups groups B103 tag103 = -336857039924138807147856 := by decide +kernel

theorem checked103 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 103))) < 0 := by
  change evalPreparedRows rows (matrix 9 3838976075) < 0
  have eq : B103 = matrix 9 3838976075 := paddedMatrix_eq pad103
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B103 tag103 deg103 modelsChecked tagOK103, score103]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B104 : AdjMatrix 9 := paddedMatrix 9 66464526658881062404638
private def tag104 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 4, 2]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36216, [0, 6, 7, 1, 2, 4, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad104 : checkPaddedMatrix 9 3839434827 66464526658881062404638 = true := by decide +kernel
private theorem tagOK104 : checkTags B104 models tag104 = true := by decide +kernel
private theorem deg104 : degree B104 0 = 4 := by decide +kernel
private theorem score104 : evalTaggedGroups groups B104 tag104 = -7113567064726549693551456 := by decide +kernel

theorem checked104 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 104))) < 0 := by
  change evalPreparedRows rows (matrix 9 3839434827) < 0
  have eq : B104 = matrix 9 3839434827 := paddedMatrix_eq pad104
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B104 tag104 deg104 modelsChecked tagOK104, score104]
  decide +kernel

private def B105 : AdjMatrix 9 := paddedMatrix 9 66519758589228346655262
private def tag105 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36076, [0, 7, 5, 1, 2, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad105 : checkPaddedMatrix 9 3851814987 66519758589228346655262 = true := by decide +kernel
private theorem tagOK105 : checkTags B105 models tag105 = true := by decide +kernel
private theorem deg105 : degree B105 0 = 4 := by decide +kernel
private theorem score105 : evalTaggedGroups groups B105 tag105 = -336857945889517542820224 := by decide +kernel

theorem checked105 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 105))) < 0 := by
  change evalPreparedRows rows (matrix 9 3851814987) < 0
  have eq : B105 = matrix 9 3851814987 := paddedMatrix_eq pad105
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B105 tag105 deg105 modelsChecked tagOK105, score105]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B106 : AdjMatrix 9 := paddedMatrix 9 66519759154377323332126
private def tag106 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101740, [0, 6, 5, 1, 4, 2, 3]), (101740, [0, 7, 5, 1, 4, 2, 3]), (101752, [0, 8, 5, 1, 4, 2, 3]), (34227, [0, 2, 3, 6, 7, 1, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad106 : checkPaddedMatrix 9 3851831371 66519759154377323332126 = true := by decide +kernel
private theorem tagOK106 : checkTags B106 models tag106 = true := by decide +kernel
private theorem deg106 : degree B106 0 = 4 := by decide +kernel
private theorem score106 : evalTaggedGroups groups B106 tag106 = -11428253321308249141838448 := by decide +kernel

theorem checked106 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 106))) < 0 := by
  change evalPreparedRows rows (matrix 9 3851831371) < 0
  have eq : B106 = matrix 9 3851831371 := paddedMatrix_eq pad106
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B106 tag106 deg106 modelsChecked tagOK106, score106]
  decide +kernel

private def B107 : AdjMatrix 9 := paddedMatrix 9 66574376213590099558942
private def tag107 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 5, 6, 1, 4]), (36076, [0, 7, 5, 3, 1, 4, 2]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 2, 6, 1, 4, 3]), (36070, [0, 8, 2, 6, 1, 3, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad107 : checkPaddedMatrix 9 3863093323 66574376213590099558942 = true := by decide +kernel
private theorem tagOK107 : checkTags B107 models tag107 = true := by decide +kernel
private theorem deg107 : degree B107 0 = 4 := by decide +kernel
private theorem score107 : evalTaggedGroups groups B107 tag107 = -336859131796426331022096 := by decide +kernel

theorem checked107 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 107))) < 0 := by
  change evalPreparedRows rows (matrix 9 3863093323) < 0
  have eq : B107 = matrix 9 3863093323 := paddedMatrix_eq pad107
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B107 tag107 deg107 modelsChecked tagOK107, score107]
  decide +kernel

end DegreeFourStarNinetyOne
