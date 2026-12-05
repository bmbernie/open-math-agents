import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B244 : AdjMatrix 9 := paddedMatrix 9 141893222670288197911070
private def tag244 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33965, [0, 3, 7, 4, 5, 1, 2]), (101606, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 4, 7, 3, 6, 1, 2]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101880, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad244 : checkPaddedMatrix 9 8104976459 141893222670288197911070 = true := by decide +kernel
private theorem tagOK244 : checkTags B244 models tag244 = true := by decide +kernel
private theorem deg244 : degree B244 0 = 4 := by decide +kernel
private theorem score244 : evalTaggedGroups groups B244 tag244 = -336853095182210453194800 := by decide +kernel

theorem checked244 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 244))) < 0 := by
  change evalPreparedRows rows (matrix 9 8104976459) < 0
  have eq : B244 = matrix 9 8104976459 := paddedMatrix_eq pad244
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B244 tag244 deg244 modelsChecked tagOK244, score244]
  decide +kernel

private def B245 : AdjMatrix 9 := paddedMatrix 9 141910910342316138414622
private def tag245 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36070, [0, 7, 1, 5, 3, 4, 2]), (101606, [0, 8, 1, 5, 2, 3, 4]), (101752, [0, 7, 6, 1, 2, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad245 : checkPaddedMatrix 9 8107788363 141910910342316138414622 = true := by decide +kernel
private theorem tagOK245 : checkTags B245 models tag245 = true := by decide +kernel
private theorem deg245 : degree B245 0 = 4 := by decide +kernel
private theorem score245 : evalTaggedGroups groups B245 tag245 = -2814675313667974051175568 := by decide +kernel

theorem checked245 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 245))) < 0 := by
  change evalPreparedRows rows (matrix 9 8107788363) < 0
  have eq : B245 = matrix 9 8107788363 := paddedMatrix_eq pad245
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B245 tag245 deg245 modelsChecked tagOK245, score245]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B246 : AdjMatrix 9 := paddedMatrix 9 141911054598250300949022
private def tag246 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 3, 4]), (101752, [0, 7, 5, 1, 2, 3, 4]), (101880, [0, 8, 5, 1, 2, 3, 4]), (481355, [0, 1, 3, 2, 4, 7, 6]), (105976, [0, 8, 6, 1, 2, 3, 4]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad246 : checkPaddedMatrix 9 8108054603 141911054598250300949022 = true := by decide +kernel
private theorem tagOK246 : checkTags B246 models tag246 = true := by decide +kernel
private theorem deg246 : degree B246 0 = 4 := by decide +kernel
private theorem score246 : evalTaggedGroups groups B246 tag246 = -792563184785749667180400 := by decide +kernel

theorem checked246 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 246))) < 0 := by
  change evalPreparedRows rows (matrix 9 8108054603) < 0
  have eq : B246 = matrix 9 8108054603 := paddedMatrix_eq pad246
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B246 tag246 deg246 modelsChecked tagOK246, score246]
  decide +kernel

private def B247 : AdjMatrix 9 := paddedMatrix 9 141911090701809790419486
private def tag247 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36070, [0, 7, 3, 5, 1, 4, 2]), (101606, [0, 8, 3, 5, 1, 2, 4]), (36070, [0, 7, 4, 6, 1, 3, 2]), (101606, [0, 8, 4, 6, 1, 2, 3]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad247 : checkPaddedMatrix 9 8108122187 141911090701809790419486 = true := by decide +kernel
private theorem tagOK247 : checkTags B247 models tag247 = true := by decide +kernel
private theorem deg247 : degree B247 0 = 4 := by decide +kernel
private theorem score247 : evalTaggedGroups groups B247 tag247 = -336853620573408118552176 := by decide +kernel

theorem checked247 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 247))) < 0 := by
  change evalPreparedRows rows (matrix 9 8108122187) < 0
  have eq : B247 = matrix 9 8108122187 := paddedMatrix_eq pad247
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B247 tag247 deg247 modelsChecked tagOK247, score247]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B248 : AdjMatrix 9 := paddedMatrix 9 141911198577090336637470
private def tag248 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 1, 2, 4, 3]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36070, [0, 6, 1, 5, 2, 4, 3]), (36070, [0, 7, 1, 5, 3, 4, 2]), (101606, [0, 8, 1, 5, 2, 3, 4]), (481355, [0, 1, 4, 2, 3, 7, 6]), (105976, [0, 8, 6, 1, 2, 4, 3]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad248 : checkPaddedMatrix 9 8108312651 141911198577090336637470 = true := by decide +kernel
private theorem tagOK248 : checkTags B248 models tag248 = true := by decide +kernel
private theorem deg248 : degree B248 0 = 4 := by decide +kernel
private theorem score248 : evalTaggedGroups groups B248 tag248 = -1846337005317318906548448 := by decide +kernel

theorem checked248 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 248))) < 0 := by
  change evalPreparedRows rows (matrix 9 8108312651) < 0
  have eq : B248 = matrix 9 8108312651 := paddedMatrix_eq pad248
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B248 tag248 deg248 modelsChecked tagOK248, score248]
  decide +kernel

private def B249 : AdjMatrix 9 := paddedMatrix 9 141911235382155432886814
private def tag249 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (36344, [0, 7, 5, 3, 4, 1, 2]), (101880, [0, 8, 5, 3, 4, 1, 2]), (36344, [0, 7, 6, 3, 4, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad249 : checkPaddedMatrix 9 8108400715 141911235382155432886814 = true := by decide +kernel
private theorem tagOK249 : checkTags B249 models tag249 = true := by decide +kernel
private theorem deg249 : degree B249 0 = 4 := by decide +kernel
private theorem score249 : evalTaggedGroups groups B249 tag249 = -6487012964595073125682512 := by decide +kernel

theorem checked249 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 249))) < 0 := by
  change evalPreparedRows rows (matrix 9 8108400715) < 0
  have eq : B249 = matrix 9 8108400715 := paddedMatrix_eq pad249
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B249 tag249 deg249 modelsChecked tagOK249, score249]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B250 : AdjMatrix 9 := paddedMatrix 9 141911270634692947722782
private def tag250 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 1, 3, 4, 2]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36070, [0, 6, 1, 5, 3, 4, 2]), (36070, [0, 7, 1, 5, 3, 4, 2]), (101606, [0, 8, 1, 5, 2, 3, 4]), (473163, [0, 1, 3, 4, 2, 6, 7]), (105976, [0, 8, 6, 1, 3, 4, 2]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad250 : checkPaddedMatrix 9 8108443723 141911270634692947722782 = true := by decide +kernel
private theorem tagOK250 : checkTags B250 models tag250 = true := by decide +kernel
private theorem deg250 : degree B250 0 = 4 := by decide +kernel
private theorem score250 : evalTaggedGroups groups B250 tag250 = -387497311282645719312384 := by decide +kernel

theorem checked250 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 250))) < 0 := by
  change evalPreparedRows rows (matrix 9 8108443723) < 0
  have eq : B250 = matrix 9 8108443723 := paddedMatrix_eq pad250
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B250 tag250 deg250 modelsChecked tagOK250, score250]
  decide +kernel

private def B251 : AdjMatrix 9 := paddedMatrix 9 141911307580486984335902
private def tag251 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 2, 3, 4, 1]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 1, 3, 4, 2]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(473163, [0, 2, 3, 4, 1, 5, 6]), (481355, [0, 3, 4, 1, 2, 5, 7]), (105976, [0, 8, 5, 2, 3, 4, 1]), (481355, [0, 3, 4, 1, 2, 6, 7]), (105976, [0, 8, 6, 2, 3, 4, 1]), (105976, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad251 : checkPaddedMatrix 9 8108535883 141911307580486984335902 = true := by decide +kernel
private theorem tagOK251 : checkTags B251 models tag251 = true := by decide +kernel
private theorem deg251 : degree B251 0 = 4 := by decide +kernel
private theorem score251 : evalTaggedGroups groups B251 tag251 = -1322211397649833555356672 := by decide +kernel

theorem checked251 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 251))) < 0 := by
  change evalPreparedRows rows (matrix 9 8108535883) < 0
  have eq : B251 = matrix 9 8108535883 := paddedMatrix_eq pad251
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B251 tag251 deg251 modelsChecked tagOK251, score251]
  decide +kernel

end DegreeFourStarNinetyOne
