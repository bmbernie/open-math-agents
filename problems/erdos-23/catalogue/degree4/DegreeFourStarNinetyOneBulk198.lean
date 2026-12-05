import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B396 : AdjMatrix 9 := paddedMatrix 9 255730395190527890227742
private def tag396 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36070, [0, 7, 3, 5, 1, 2, 4]), (101612, [0, 8, 5, 3, 1, 2, 4]), (101612, [0, 7, 6, 4, 1, 2, 3]), (36070, [0, 8, 4, 6, 1, 2, 3]), (481355, [0, 1, 2, 3, 4, 8, 7])]
  | _ => []

private theorem pad396 : checkPaddedMatrix 9 14660673611 255730395190527890227742 = true := by decide +kernel
private theorem tagOK396 : checkTags B396 models tag396 = true := by decide +kernel
private theorem deg396 : degree B396 0 = 4 := by decide +kernel
private theorem score396 : evalTaggedGroups groups B396 tag396 = -4590508268149689096719136 := by decide +kernel

theorem checked396 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 396))) < 0 := by
  change evalPreparedRows rows (matrix 9 14660673611) < 0
  have eq : B396 = matrix 9 14660673611 := paddedMatrix_eq pad396
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B396 tag396 deg396 modelsChecked tagOK396, score396]
  decide +kernel

private def B397 : AdjMatrix 9 := paddedMatrix 9 264932946879618570535454
private def tag397 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36076, [0, 7, 5, 1, 2, 4, 3]), (36076, [0, 8, 5, 1, 3, 4, 2]), (36216, [0, 7, 6, 2, 3, 4, 1]), (36216, [0, 8, 6, 3, 2, 4, 1]), (36216, [0, 8, 7, 4, 2, 3, 1])]
  | _ => []

private theorem pad397 : checkPaddedMatrix 9 15142881355 264932946879618570535454 = true := by decide +kernel
private theorem tagOK397 : checkTags B397 models tag397 = true := by decide +kernel
private theorem deg397 : degree B397 0 = 4 := by decide +kernel
private theorem score397 : evalTaggedGroups groups B397 tag397 = -336853379122588653810336 := by decide +kernel

theorem checked397 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 397))) < 0 := by
  change evalPreparedRows rows (matrix 9 15142881355) < 0
  have eq : B397 = matrix 9 15142881355 := paddedMatrix_eq pad397
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B397 tag397 deg397 modelsChecked tagOK397, score397]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B398 : AdjMatrix 9 := paddedMatrix 9 264970056544963279471134
private def tag398 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36076, [0, 8, 5, 1, 3, 4, 2]), (34227, [0, 3, 4, 6, 7, 1, 2]), (34227, [0, 3, 4, 6, 8, 1, 2]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad398 : checkPaddedMatrix 9 15151663179 264970056544963279471134 = true := by decide +kernel
private theorem tagOK398 : checkTags B398 models tag398 = true := by decide +kernel
private theorem deg398 : degree B398 0 = 4 := by decide +kernel
private theorem score398 : evalTaggedGroups groups B398 tag398 = -19229545391955156372358512 := by decide +kernel

theorem checked398 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 398))) < 0 := by
  change evalPreparedRows rows (matrix 9 15151663179) < 0
  have eq : B398 = matrix 9 15151663179 := paddedMatrix_eq pad398
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B398 tag398 deg398 modelsChecked tagOK398, score398]
  decide +kernel

private def B399 : AdjMatrix 9 := paddedMatrix 9 265229781523595853611550
private def tag399 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36216, [0, 6, 5, 1, 2, 3, 4]), (36216, [0, 7, 5, 2, 1, 4, 3]), (101740, [0, 8, 5, 1, 2, 3, 4]), (101740, [0, 7, 6, 1, 3, 2, 4]), (36216, [0, 8, 6, 3, 1, 4, 2]), (36216, [0, 8, 7, 4, 2, 3, 1])]
  | _ => []

private theorem pad399 : checkPaddedMatrix 9 15208880203 265229781523595853611550 = true := by decide +kernel
private theorem tagOK399 : checkTags B399 models tag399 = true := by decide +kernel
private theorem deg399 : degree B399 0 = 4 := by decide +kernel
private theorem score399 : evalTaggedGroups groups B399 tag399 = -1336145625416112712106112 := by decide +kernel

theorem checked399 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 399))) < 0 := by
  change evalPreparedRows rows (matrix 9 15208880203) < 0
  have eq : B399 = matrix 9 15208880203 := paddedMatrix_eq pad399
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B399 tag399 deg399 modelsChecked tagOK399, score399]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B400 : AdjMatrix 9 := paddedMatrix 9 283895512988457472672286
private def tag400 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (101612, [0, 8, 5, 1, 2, 3, 4]), (101752, [0, 7, 6, 2, 1, 3, 4]), (101752, [0, 8, 6, 2, 1, 3, 4]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad400 : checkPaddedMatrix 9 16232155211 283895512988457472672286 = true := by decide +kernel
private theorem tagOK400 : checkTags B400 models tag400 = true := by decide +kernel
private theorem deg400 : degree B400 0 = 4 := by decide +kernel
private theorem score400 : evalTaggedGroups groups B400 tag400 = -14332268241635120897524128 := by decide +kernel

theorem checked400 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 400))) < 0 := by
  change evalPreparedRows rows (matrix 9 16232155211) < 0
  have eq : B400 = matrix 9 16232155211 := paddedMatrix_eq pad400
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B400 tag400 deg400 modelsChecked tagOK400, score400]
  decide +kernel

private def B401 : AdjMatrix 9 := paddedMatrix 9 283896488022183434797598
private def tag401 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(101612, [0, 6, 5, 1, 2, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (101612, [0, 8, 5, 1, 2, 3, 4]), (473163, [0, 2, 3, 4, 1, 6, 7]), (473163, [0, 2, 3, 4, 1, 6, 8]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad401 : checkPaddedMatrix 9 16233924683 283896488022183434797598 = true := by decide +kernel
private theorem tagOK401 : checkTags B401 models tag401 = true := by decide +kernel
private theorem deg401 : degree B401 0 = 4 := by decide +kernel
private theorem score401 : evalTaggedGroups groups B401 tag401 = -7700694603068694536020512 := by decide +kernel

theorem checked401 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 401))) < 0 := by
  change evalPreparedRows rows (matrix 9 16233924683) < 0
  have eq : B401 = matrix 9 16233924683 := paddedMatrix_eq pad401
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B401 tag401 deg401 modelsChecked tagOK401, score401]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B402 : AdjMatrix 9 := paddedMatrix 9 330921046644216125915678
private def tag402 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36066, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad402 : checkPaddedMatrix 9 18870706251 330921046644216125915678 = true := by decide +kernel
private theorem tagOK402 : checkTags B402 models tag402 = true := by decide +kernel
private theorem deg402 : degree B402 0 = 4 := by decide +kernel
private theorem score402 : evalTaggedGroups groups B402 tag402 = -33389646816164541441374592 := by decide +kernel

theorem checked402 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 402))) < 0 := by
  change evalPreparedRows rows (matrix 9 18870706251) < 0
  have eq : B402 = matrix 9 18870706251 := paddedMatrix_eq pad402
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B402 tag402 deg402 modelsChecked tagOK402, score402]
  decide +kernel

private def B403 : AdjMatrix 9 := paddedMatrix 9 330921625356768243024414
private def tag403 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36066, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36076, [0, 8, 6, 4, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad403 : checkPaddedMatrix 9 18871754827 330921625356768243024414 = true := by decide +kernel
private theorem tagOK403 : checkTags B403 models tag403 = true := by decide +kernel
private theorem deg403 : degree B403 0 = 4 := by decide +kernel
private theorem score403 : evalTaggedGroups groups B403 tag403 = -336863510558565017542848 := by decide +kernel

theorem checked403 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 403))) < 0 := by
  change evalPreparedRows rows (matrix 9 18871754827) < 0
  have eq : B403 = matrix 9 18871754827 := paddedMatrix_eq pad403
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B403 tag403 deg403 modelsChecked tagOK403, score403]
  decide +kernel

end DegreeFourStarNinetyOne
