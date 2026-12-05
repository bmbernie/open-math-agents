import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B180 : AdjMatrix 9 := paddedMatrix 9 123040288393082079412766
private def tag180 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 2, 3, 4, 1]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(473163, [0, 2, 3, 4, 1, 5, 6]), (473163, [0, 2, 3, 4, 1, 5, 7]), (481355, [0, 3, 4, 1, 2, 5, 8]), (473163, [0, 2, 3, 4, 1, 6, 7]), (481355, [0, 3, 4, 1, 2, 6, 8]), (481355, [0, 3, 4, 1, 2, 7, 8])]
  | _ => []

private theorem pad180 : checkPaddedMatrix 9 7038988363 123040288393082079412766 = true := by decide +kernel
private theorem tagOK180 : checkTags B180 models tag180 = true := by decide +kernel
private theorem deg180 : degree B180 0 = 4 := by decide +kernel
private theorem score180 : evalTaggedGroups groups B180 tag180 = -3243113808144403231752192 := by decide +kernel

theorem checked180 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 180))) < 0 := by
  change evalPreparedRows rows (matrix 9 7038988363) < 0
  have eq : B180 = matrix 9 7038988363 := paddedMatrix_eq pad180
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B180 tag180 deg180 modelsChecked tagOK180, score180]
  decide +kernel

private def B181 : AdjMatrix 9 := paddedMatrix 9 123335043563690213687838
private def tag181 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (36070, [0, 8, 1, 5, 3, 4, 2]), (101752, [0, 7, 6, 2, 1, 3, 4]), (101752, [0, 8, 6, 1, 2, 3, 4]), (481355, [0, 3, 4, 1, 2, 7, 8])]
  | _ => []

private theorem pad181 : checkPaddedMatrix 9 7105349707 123335043563690213687838 = true := by decide +kernel
private theorem tagOK181 : checkTags B181 models tag181 = true := by decide +kernel
private theorem deg181 : degree B181 0 = 4 := by decide +kernel
private theorem score181 : evalTaggedGroups groups B181 tag181 = -8103482946565375479256080 := by decide +kernel

theorem checked181 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 181))) < 0 := by
  change evalPreparedRows rows (matrix 9 7105349707) < 0
  have eq : B181 = matrix 9 7105349707 := paddedMatrix_eq pad181
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B181 tag181 deg181 modelsChecked tagOK181, score181]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B182 : AdjMatrix 9 := paddedMatrix 9 132466177587687375340062
private def tag182 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 2, 4]), (36070, [0, 7, 3, 5, 1, 4, 2]), (36070, [0, 8, 3, 5, 2, 4, 1]), (101752, [0, 7, 6, 1, 2, 3, 4]), (101752, [0, 8, 6, 2, 1, 3, 4]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad182 : checkPaddedMatrix 9 7570923595 132466177587687375340062 = true := by decide +kernel
private theorem tagOK182 : checkTags B182 models tag182 = true := by decide +kernel
private theorem deg182 : degree B182 0 = 4 := by decide +kernel
private theorem score182 : evalTaggedGroups groups B182 tag182 = -336851913841286439922272 := by decide +kernel

theorem checked182 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 182))) < 0 := by
  change evalPreparedRows rows (matrix 9 7570923595) < 0
  have eq : B182 = matrix 9 7570923595 := paddedMatrix_eq pad182
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B182 tag182 deg182 modelsChecked tagOK182, score182]
  decide +kernel

private def B183 : AdjMatrix 9 := paddedMatrix 9 132466321632511010390558
private def tag183 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 3, 4]), (101752, [0, 7, 5, 1, 2, 3, 4]), (101752, [0, 8, 5, 2, 1, 3, 4]), (481355, [0, 1, 3, 2, 4, 7, 6]), (481355, [0, 2, 3, 1, 4, 8, 6]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad183 : checkPaddedMatrix 9 7571183691 132466321632511010390558 = true := by decide +kernel
private theorem tagOK183 : checkTags B183 models tag183 = true := by decide +kernel
private theorem deg183 : degree B183 0 = 4 := by decide +kernel
private theorem score183 : evalTaggedGroups groups B183 tag183 = -2586587461184513851568352 := by decide +kernel

theorem checked183 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 183))) < 0 := by
  change evalPreparedRows rows (matrix 9 7571183691) < 0
  have eq : B183 = matrix 9 7571183691 := paddedMatrix_eq pad183
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B183 tag183 deg183 modelsChecked tagOK183, score183]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B184 : AdjMatrix 9 := paddedMatrix 9 132466357736070499861022
private def tag184 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36070, [0, 7, 3, 5, 1, 4, 2]), (36070, [0, 8, 3, 5, 2, 4, 1]), (36070, [0, 7, 4, 6, 1, 3, 2]), (36070, [0, 8, 4, 6, 2, 3, 1]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad184 : checkPaddedMatrix 9 7571251275 132466357736070499861022 = true := by decide +kernel
private theorem tagOK184 : checkTags B184 models tag184 = true := by decide +kernel
private theorem deg184 : degree B184 0 = 4 := by decide +kernel
private theorem score184 : evalTaggedGroups groups B184 tag184 = -336851081132163847698240 := by decide +kernel

theorem checked184 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 184))) < 0 := by
  change evalPreparedRows rows (matrix 9 7571251275) < 0
  have eq : B184 = matrix 9 7571251275 := paddedMatrix_eq pad184
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B184 tag184 deg184 modelsChecked tagOK184, score184]
  decide +kernel

private def B185 : AdjMatrix 9 := paddedMatrix 9 132466358019740204859934
private def tag185 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36070, [0, 7, 4, 5, 1, 3, 2]), (36070, [0, 8, 4, 5, 2, 3, 1]), (36070, [0, 7, 4, 6, 1, 3, 2]), (36070, [0, 8, 4, 6, 2, 3, 1]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad185 : checkPaddedMatrix 9 7571259467 132466358019740204859934 = true := by decide +kernel
private theorem tagOK185 : checkTags B185 models tag185 = true := by decide +kernel
private theorem deg185 : degree B185 0 = 4 := by decide +kernel
private theorem score185 : evalTaggedGroups groups B185 tag185 = -8231854802412305557623744 := by decide +kernel

theorem checked185 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 185))) < 0 := by
  change evalPreparedRows rows (matrix 9 7571259467) < 0
  have eq : B185 = matrix 9 7571259467 := paddedMatrix_eq pad185
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B185 tag185 deg185 modelsChecked tagOK185, score185]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B186 : AdjMatrix 9 := paddedMatrix 9 132466430358813531243038
private def tag186 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 2, 4, 1, 3]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36216, [0, 5, 6, 4, 2, 3, 1]), (36344, [0, 7, 5, 3, 4, 1, 2]), (36344, [0, 8, 5, 3, 4, 2, 1]), (101752, [0, 7, 6, 4, 2, 1, 3]), (36344, [0, 8, 6, 2, 4, 3, 1]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad186 : checkPaddedMatrix 9 7571398731 132466430358813531243038 = true := by decide +kernel
private theorem tagOK186 : checkTags B186 models tag186 = true := by decide +kernel
private theorem deg186 : degree B186 0 = 4 := by decide +kernel
private theorem score186 : evalTaggedGroups groups B186 tag186 = -2943559765508804306740368 := by decide +kernel

theorem checked186 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 186))) < 0 := by
  change evalPreparedRows rows (matrix 9 7571398731) < 0
  have eq : B186 = matrix 9 7571398731 := paddedMatrix_eq pad186
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B186 tag186 deg186 modelsChecked tagOK186, score186]
  decide +kernel

private def B187 : AdjMatrix 9 := paddedMatrix 9 132466466033567814500894
private def tag187 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 4, 3]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(481355, [0, 1, 2, 3, 4, 6, 5]), (481355, [0, 1, 3, 2, 4, 7, 5]), (481355, [0, 2, 3, 1, 4, 8, 5]), (481355, [0, 1, 4, 2, 3, 7, 6]), (481355, [0, 2, 4, 1, 3, 8, 6]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad187 : checkPaddedMatrix 9 7571454027 132466466033567814500894 = true := by decide +kernel
private theorem tagOK187 : checkTags B187 models tag187 = true := by decide +kernel
private theorem deg187 : degree B187 0 = 4 := by decide +kernel
private theorem score187 : evalTaggedGroups groups B187 tag187 = -3466715161162178058190848 := by decide +kernel

theorem checked187 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 187))) < 0 := by
  change evalPreparedRows rows (matrix 9 7571454027) < 0
  have eq : B187 = matrix 9 7571454027 := paddedMatrix_eq pad187
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B187 tag187 deg187 modelsChecked tagOK187, score187]
  decide +kernel

end DegreeFourStarNinetyOne
