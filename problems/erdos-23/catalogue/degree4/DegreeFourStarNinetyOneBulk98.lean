import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B196 : AdjMatrix 9 := paddedMatrix 9 132484804480144242901534
private def tag196 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36070, [0, 7, 3, 5, 2, 4, 1]), (36070, [0, 8, 3, 5, 2, 4, 1]), (36070, [0, 7, 4, 6, 2, 3, 1]), (36070, [0, 8, 4, 6, 2, 3, 1]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad196 : checkPaddedMatrix 9 7575445579 132484804480144242901534 = true := by decide +kernel
private theorem tagOK196 : checkTags B196 models tag196 = true := by decide +kernel
private theorem deg196 : degree B196 0 = 4 := by decide +kernel
private theorem score196 : evalTaggedGroups groups B196 tag196 = -4384519644130742609835264 := by decide +kernel

theorem checked196 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 196))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575445579) < 0
  have eq : B196 = matrix 9 7575445579 := paddedMatrix_eq pad196
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B196 tag196 deg196 modelsChecked tagOK196, score196]
  decide +kernel

private def B197 : AdjMatrix 9 := paddedMatrix 9 132484804763813947900446
private def tag197 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36070, [0, 7, 4, 5, 2, 3, 1]), (36070, [0, 8, 4, 5, 2, 3, 1]), (36070, [0, 7, 4, 6, 2, 3, 1]), (36070, [0, 8, 4, 6, 2, 3, 1]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad197 : checkPaddedMatrix 9 7575453771 132484804763813947900446 = true := by decide +kernel
private theorem tagOK197 : checkTags B197 models tag197 = true := by decide +kernel
private theorem deg197 : degree B197 0 = 4 := by decide +kernel
private theorem score197 : evalTaggedGroups groups B197 tag197 = -2105957449943352746855424 := by decide +kernel

theorem checked197 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 197))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575453771) < 0
  have eq : B197 = matrix 9 7575453771 := paddedMatrix_eq pad197
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B197 tag197 deg197 modelsChecked tagOK197, score197]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B198 : AdjMatrix 9 := paddedMatrix 9 132484949019748110434846
private def tag198 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36344, [0, 7, 5, 2, 4, 3, 1]), (36344, [0, 8, 5, 2, 4, 3, 1]), (36344, [0, 7, 6, 3, 4, 2, 1]), (36344, [0, 8, 6, 3, 4, 2, 1]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad198 : checkPaddedMatrix 9 7575720011 132484949019748110434846 = true := by decide +kernel
private theorem tagOK198 : checkTags B198 models tag198 = true := by decide +kernel
private theorem deg198 : degree B198 0 = 4 := by decide +kernel
private theorem score198 : evalTaggedGroups groups B198 tag198 = -336849839455840819967808 := by decide +kernel

theorem checked198 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 198))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575720011) < 0
  have eq : B198 = matrix 9 7575720011 := paddedMatrix_eq pad198
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B198 tag198 deg198 modelsChecked tagOK198, score198]
  decide +kernel

private def B199 : AdjMatrix 9 := paddedMatrix 9 132484949160489885368862
private def tag199 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (36344, [0, 7, 5, 3, 4, 2, 1]), (36344, [0, 8, 5, 3, 4, 2, 1]), (36344, [0, 7, 6, 3, 4, 2, 1]), (36344, [0, 8, 6, 3, 4, 2, 1]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad199 : checkPaddedMatrix 9 7575724107 132484949160489885368862 = true := by decide +kernel
private theorem tagOK199 : checkTags B199 models tag199 = true := by decide +kernel
private theorem deg199 : degree B199 0 = 4 := by decide +kernel
private theorem score199 : evalTaggedGroups groups B199 tag199 = -591161828747198124651264 := by decide +kernel

theorem checked199 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 199))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575724107) < 0
  have eq : B199 = matrix 9 7575724107 := paddedMatrix_eq pad199
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B199 tag199 deg199 modelsChecked tagOK199, score199]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B200 : AdjMatrix 9 := paddedMatrix 9 132484985118913873625630
private def tag200 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 1, 2, 4, 3]), (1246, [0, 6, 1, 3, 4, 2]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(481355, [0, 1, 4, 2, 3, 6, 5]), (481355, [0, 2, 4, 1, 3, 7, 5]), (481355, [0, 2, 4, 1, 3, 8, 5]), (481355, [0, 3, 4, 1, 2, 7, 6]), (481355, [0, 3, 4, 1, 2, 8, 6]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad200 : checkPaddedMatrix 9 7575787595 132484985118913873625630 = true := by decide +kernel
private theorem tagOK200 : checkTags B200 models tag200 = true := by decide +kernel
private theorem deg200 : degree B200 0 = 4 := by decide +kernel
private theorem score200 : evalTaggedGroups groups B200 tag200 = -3470986640152131347718144 := by decide +kernel

theorem checked200 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 200))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575787595) < 0
  have eq : B200 = matrix 9 7575787595 := paddedMatrix_eq pad200
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B200 tag200 deg200 modelsChecked tagOK200, score200]
  decide +kernel

private def B201 : AdjMatrix 9 := paddedMatrix 9 132484985259655648559646
private def tag201 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 1, 3, 4, 2]), (1246, [0, 6, 1, 3, 4, 2]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(473163, [0, 1, 3, 4, 2, 5, 6]), (481355, [0, 3, 4, 1, 2, 7, 5]), (481355, [0, 3, 4, 1, 2, 8, 5]), (481355, [0, 3, 4, 1, 2, 7, 6]), (481355, [0, 3, 4, 1, 2, 8, 6]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad201 : checkPaddedMatrix 9 7575791691 132484985259655648559646 = true := by decide +kernel
private theorem tagOK201 : checkTags B201 models tag201 = true := by decide +kernel
private theorem deg201 : degree B201 0 = 4 := by decide +kernel
private theorem score201 : evalTaggedGroups groups B201 tag201 = -3475258119142084637245440 := by decide +kernel

theorem checked201 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 201))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575791691) < 0
  have eq : B201 = matrix 9 7575791691 := paddedMatrix_eq pad201
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B201 tag201 deg201 modelsChecked tagOK201, score201]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B202 : AdjMatrix 9 := paddedMatrix 9 132485020582561932657182
private def tag202 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(101752, [0, 6, 5, 2, 1, 3, 4]), (101752, [0, 7, 5, 2, 1, 3, 4]), (101752, [0, 8, 5, 2, 1, 3, 4]), (473163, [0, 2, 3, 4, 1, 6, 7]), (473163, [0, 2, 3, 4, 1, 6, 8]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad202 : checkPaddedMatrix 9 7575836747 132485020582561932657182 = true := by decide +kernel
private theorem tagOK202 : checkTags B202 models tag202 = true := by decide +kernel
private theorem deg202 : degree B202 0 = 4 := by decide +kernel
private theorem score202 : evalTaggedGroups groups B202 tag202 = -6506399579411844198705024 := by decide +kernel

theorem checked202 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 202))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575836747) < 0
  have eq : B202 = matrix 9 7575836747 := paddedMatrix_eq pad202
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B202 tag202 deg202 modelsChecked tagOK202, score202]
  decide +kernel

private def B203 : AdjMatrix 9 := paddedMatrix 9 132485021358821436817950
private def tag203 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 2, 3, 4, 1]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 2, 3, 4, 1])]
  | 6 => [(473163, [0, 2, 3, 4, 1, 5, 6]), (473163, [0, 2, 3, 4, 1, 5, 7]), (473163, [0, 2, 3, 4, 1, 5, 8]), (473163, [0, 2, 3, 4, 1, 6, 7]), (473163, [0, 2, 3, 4, 1, 6, 8]), (473163, [0, 2, 3, 4, 1, 7, 8])]
  | _ => []

private theorem pad203 : checkPaddedMatrix 9 7575859275 132485021358821436817950 = true := by decide +kernel
private theorem tagOK203 : checkTags B203 models tag203 = true := by decide +kernel
private theorem deg203 : degree B203 0 = 4 := by decide +kernel
private theorem score203 : evalTaggedGroups groups B203 tag203 = -2546680875151359015272448 := by decide +kernel

theorem checked203 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 203))) < 0 := by
  change evalPreparedRows rows (matrix 9 7575859275) < 0
  have eq : B203 = matrix 9 7575859275 := paddedMatrix_eq pad203
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B203 tag203 deg203 modelsChecked tagOK203, score203]
  decide +kernel

end DegreeFourStarNinetyOne
