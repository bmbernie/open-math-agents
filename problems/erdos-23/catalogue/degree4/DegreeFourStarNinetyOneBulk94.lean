import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B188 : AdjMatrix 9 := paddedMatrix 9 132466502416416142328350
private def tag188 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (36344, [0, 7, 5, 3, 4, 1, 2]), (36344, [0, 8, 5, 3, 4, 2, 1]), (36344, [0, 7, 6, 3, 4, 1, 2]), (36344, [0, 8, 6, 3, 4, 2, 1]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad188 : checkPaddedMatrix 9 7571529803 132466502416416142328350 = true := by decide +kernel
private theorem tagOK188 : checkTags B188 models tag188 = true := by decide +kernel
private theorem deg188 : degree B188 0 = 4 := by decide +kernel
private theorem score188 : evalTaggedGroups groups B188 tag188 = -9472933404318177176298048 := by decide +kernel

theorem checked188 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 188))) < 0 := by
  change evalPreparedRows rows (matrix 9 7571529803) < 0
  have eq : B188 = matrix 9 7571529803 := paddedMatrix_eq pad188
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B188 tag188 deg188 modelsChecked tagOK188, score188]
  decide +kernel

private def B189 : AdjMatrix 9 := paddedMatrix 9 132466756300239492448798
private def tag189 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 2, 4]), (36070, [0, 7, 3, 5, 1, 4, 2]), (36070, [0, 8, 3, 5, 2, 4, 1]), (101752, [0, 7, 6, 1, 2, 3, 4]), (101752, [0, 8, 6, 2, 1, 3, 4]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad189 : checkPaddedMatrix 9 7571972171 132466756300239492448798 = true := by decide +kernel
private theorem tagOK189 : checkTags B189 models tag189 = true := by decide +kernel
private theorem deg189 : degree B189 0 = 4 := by decide +kernel
private theorem score189 : evalTaggedGroups groups B189 tag189 = -336857690617744140516096 := by decide +kernel

theorem checked189 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 189))) < 0 := by
  change evalPreparedRows rows (matrix 9 7571972171) < 0
  have eq : B189 = matrix 9 7571972171 := paddedMatrix_eq pad189
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B189 tag189 deg189 modelsChecked tagOK189, score189]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B190 : AdjMatrix 9 := paddedMatrix 9 132466864740677588435486
private def tag190 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(101740, [0, 6, 5, 1, 4, 2, 3]), (36344, [0, 7, 5, 1, 4, 3, 2]), (101752, [0, 8, 5, 4, 1, 2, 3]), (101752, [0, 7, 6, 3, 2, 1, 4]), (36344, [0, 8, 6, 2, 3, 4, 1]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad190 : checkPaddedMatrix 9 7572179019 132466864740677588435486 = true := by decide +kernel
private theorem tagOK190 : checkTags B190 models tag190 = true := by decide +kernel
private theorem deg190 : degree B190 0 = 4 := by decide +kernel
private theorem score190 : evalTaggedGroups groups B190 tag190 = -3358789911445256529091776 := by decide +kernel

theorem checked190 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 190))) < 0 := by
  change evalPreparedRows rows (matrix 9 7572179019) < 0
  have eq : B190 = matrix 9 7572179019 := paddedMatrix_eq pad190
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B190 tag190 deg190 modelsChecked tagOK190, score190]
  decide +kernel

private def B191 : AdjMatrix 9 := paddedMatrix 9 132466936448622616969758
private def tag191 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36070, [0, 7, 3, 5, 1, 4, 2]), (36070, [0, 8, 3, 5, 2, 4, 1]), (36070, [0, 7, 4, 6, 1, 3, 2]), (36070, [0, 8, 4, 6, 2, 3, 1]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad191 : checkPaddedMatrix 9 7572299851 132466936448622616969758 = true := by decide +kernel
private theorem tagOK191 : checkTags B191 models tag191 = true := by decide +kernel
private theorem deg191 : degree B191 0 = 4 := by decide +kernel
private theorem score191 : evalTaggedGroups groups B191 tag191 = -336854813252101622420544 := by decide +kernel

theorem checked191 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 191))) < 0 := by
  change evalPreparedRows rows (matrix 9 7572299851) < 0
  have eq : B191 = matrix 9 7572299851 := paddedMatrix_eq pad191
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B191 tag191 deg191 modelsChecked tagOK191, score191]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B192 : AdjMatrix 9 := paddedMatrix 9 132467080493446252020254
private def tag192 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(101740, [0, 6, 5, 1, 2, 3, 4]), (101752, [0, 7, 5, 1, 2, 3, 4]), (101752, [0, 8, 5, 2, 1, 3, 4]), (36344, [0, 7, 6, 3, 4, 1, 2]), (36344, [0, 8, 6, 3, 4, 2, 1]), (481355, [0, 3, 4, 1, 2, 8, 7])]
  | _ => []

private theorem pad192 : checkPaddedMatrix 9 7572559947 132467080493446252020254 = true := by decide +kernel
private theorem tagOK192 : checkTags B192 models tag192 = true := by decide +kernel
private theorem deg192 : degree B192 0 = 4 := by decide +kernel
private theorem score192 : evalTaggedGroups groups B192 tag192 = -4762805643228647753140608 := by decide +kernel

theorem checked192 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 192))) < 0 := by
  change evalPreparedRows rows (matrix 9 7572559947) < 0
  have eq : B192 = matrix 9 7572559947 := paddedMatrix_eq pad192
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B192 tag192 deg192 modelsChecked tagOK192, score192]
  decide +kernel

private def B193 : AdjMatrix 9 := paddedMatrix 9 132484624191019343446558
private def tag193 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(33965, [0, 2, 6, 1, 5, 3, 4]), (36070, [0, 7, 2, 5, 3, 4, 1]), (36070, [0, 8, 2, 5, 3, 4, 1]), (101752, [0, 7, 6, 2, 1, 3, 4]), (101752, [0, 8, 6, 2, 1, 3, 4]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad193 : checkPaddedMatrix 9 7575113803 132484624191019343446558 = true := by decide +kernel
private theorem tagOK193 : checkTags B193 models tag193 = true := by decide +kernel
private theorem deg193 : degree B193 0 = 4 := by decide +kernel
private theorem score193 : evalTaggedGroups groups B193 tag193 = -4653925278795540057213504 := by decide +kernel

theorem checked193 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 193))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575113803) < 0
  have eq : B193 = matrix 9 7575113803 := paddedMatrix_eq pad193
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B193 tag193 deg193 modelsChecked tagOK193, score193]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B194 : AdjMatrix 9 := paddedMatrix 9 132484624331761118380574
private def tag194 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 2, 4]), (36070, [0, 7, 3, 5, 2, 4, 1]), (36070, [0, 8, 3, 5, 2, 4, 1]), (101752, [0, 7, 6, 2, 1, 3, 4]), (101752, [0, 8, 6, 2, 1, 3, 4]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad194 : checkPaddedMatrix 9 7575117899 132484624331761118380574 = true := by decide +kernel
private theorem tagOK194 : checkTags B194 models tag194 = true := by decide +kernel
private theorem deg194 : degree B194 0 = 4 := by decide +kernel
private theorem score194 : evalTaggedGroups groups B194 tag194 = -3588734205135928245170016 := by decide +kernel

theorem checked194 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 194))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575117899) < 0
  have eq : B194 = matrix 9 7575117899 := paddedMatrix_eq pad194
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B194 tag194 deg194 modelsChecked tagOK194, score194]
  decide +kernel

private def B195 : AdjMatrix 9 := paddedMatrix 9 132484768376584753431070
private def tag195 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 3, 4]), (101752, [0, 7, 5, 2, 1, 3, 4]), (101752, [0, 8, 5, 2, 1, 3, 4]), (481355, [0, 2, 3, 1, 4, 7, 6]), (481355, [0, 2, 3, 1, 4, 8, 6]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad195 : checkPaddedMatrix 9 7575377995 132484768376584753431070 = true := by decide +kernel
private theorem tagOK195 : checkTags B195 models tag195 = true := by decide +kernel
private theorem deg195 : degree B195 0 = 4 := by decide +kernel
private theorem score195 : evalTaggedGroups groups B195 tag195 = -3348361617210675626620320 := by decide +kernel

theorem checked195 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 195))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575377995) < 0
  have eq : B195 = matrix 9 7575377995 := paddedMatrix_eq pad195
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B195 tag195 deg195 modelsChecked tagOK195, score195]
  decide +kernel

end DegreeFourStarNinetyOne
