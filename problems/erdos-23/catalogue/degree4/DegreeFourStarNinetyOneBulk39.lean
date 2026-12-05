import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B78 : AdjMatrix 9 := paddedMatrix 9 66224606180449366458910
private def tag78 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad78 : checkPaddedMatrix 9 3784706123 66224606180449366458910 = true := by decide +kernel
private theorem tagOK78 : checkTags B78 models tag78 = true := by decide +kernel
private theorem deg78 : degree B78 0 = 4 := by decide +kernel
private theorem score78 : evalTaggedGroups groups B78 tag78 = -336859105108901741321328 := by decide +kernel

theorem checked78 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 78))) < 0 := by
  change evalPreparedRows rows (matrix 9 3784706123) < 0
  have eq : B78 = matrix 9 3784706123 := paddedMatrix_eq pad78
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B78 tag78 deg78 modelsChecked tagOK78, score78]
  decide +kernel

private def B79 : AdjMatrix 9 := paddedMatrix 9 66242691024668831711774
private def tag79 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (101752, [0, 7, 5, 2, 4, 1, 3]), (101752, [0, 8, 5, 2, 4, 1, 3]), (101752, [0, 7, 6, 3, 4, 1, 2]), (101752, [0, 8, 6, 3, 4, 1, 2]), (473163, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad79 : checkPaddedMatrix 9 3788263499 66242691024668831711774 = true := by decide +kernel
private theorem tagOK79 : checkTags B79 models tag79 = true := by decide +kernel
private theorem deg79 : degree B79 0 = 4 := by decide +kernel
private theorem score79 : evalTaggedGroups groups B79 tag79 = -4840767736673214387450816 := by decide +kernel

theorem checked79 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 79))) < 0 := by
  change evalPreparedRows rows (matrix 9 3788263499) < 0
  have eq : B79 = matrix 9 3788263499 := paddedMatrix_eq pad79
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B79 tag79 deg79 modelsChecked tagOK79, score79]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B80 : AdjMatrix 9 := paddedMatrix 9 66279295721671955513886
private def tag80 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (36066, [0, 7, 2, 5, 1, 4, 3]), (36070, [0, 8, 2, 5, 1, 3, 4]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad80 : checkPaddedMatrix 9 3796111435 66279295721671955513886 = true := by decide +kernel
private theorem tagOK80 : checkTags B80 models tag80 = true := by decide +kernel
private theorem deg80 : degree B80 0 = 4 := by decide +kernel
private theorem score80 : evalTaggedGroups groups B80 tag80 = -8089078643698821352889040 := by decide +kernel

theorem checked80 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 80))) < 0 := by
  change evalPreparedRows rows (matrix 9 3796111435) < 0
  have eq : B80 = matrix 9 3796111435 := paddedMatrix_eq pad80
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B80 tag80 deg80 modelsChecked tagOK80, score80]
  decide +kernel

private def B81 : AdjMatrix 9 := paddedMatrix 9 66279295862413730447902
private def tag81 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (36066, [0, 7, 3, 5, 1, 4, 2]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad81 : checkPaddedMatrix 9 3796115531 66279295862413730447902 = true := by decide +kernel
private theorem tagOK81 : checkTags B81 models tag81 = true := by decide +kernel
private theorem deg81 : degree B81 0 = 4 := by decide +kernel
private theorem score81 : evalTaggedGroups groups B81 tag81 = -4277567233946609329832064 := by decide +kernel

theorem checked81 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 81))) < 0 := by
  change evalPreparedRows rows (matrix 9 3796115531) < 0
  have eq : B81 = matrix 9 3796115531 := paddedMatrix_eq pad81
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B81 tag81 deg81 modelsChecked tagOK81, score81]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B82 : AdjMatrix 9 := paddedMatrix 9 66279475799677754393118
private def tag82 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 1, 4, 6, 7, 2, 3]), (101752, [0, 8, 6, 1, 4, 2, 3]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad82 : checkPaddedMatrix 9 3796437067 66279475799677754393118 = true := by decide +kernel
private theorem tagOK82 : checkTags B82 models tag82 = true := by decide +kernel
private theorem deg82 : degree B82 0 = 4 := by decide +kernel
private theorem score82 : evalTaggedGroups groups B82 tag82 = -2686856397192682468060032 := by decide +kernel

theorem checked82 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 82))) < 0 := by
  change evalPreparedRows rows (matrix 9 3796437067) < 0
  have eq : B82 = matrix 9 3796437067 := paddedMatrix_eq pad82
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B82 tag82 deg82 modelsChecked tagOK82, score82]
  decide +kernel

private def B83 : AdjMatrix 9 := paddedMatrix 9 66279874434224072622622
private def tag83 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 2, 3, 1, 4]), (36066, [0, 7, 2, 5, 1, 4, 3]), (36070, [0, 8, 2, 5, 1, 3, 4]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad83 : checkPaddedMatrix 9 3797160011 66279874434224072622622 = true := by decide +kernel
private theorem tagOK83 : checkTags B83 models tag83 = true := by decide +kernel
private theorem deg83 : degree B83 0 = 4 := by decide +kernel
private theorem score83 : evalTaggedGroups groups B83 tag83 = -336851810190557053371936 := by decide +kernel

theorem checked83 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 83))) < 0 := by
  change evalPreparedRows rows (matrix 9 3797160011) < 0
  have eq : B83 = matrix 9 3797160011 := paddedMatrix_eq pad83
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B83 tag83 deg83 modelsChecked tagOK83, score83]
  decide +kernel

end DegreeFourStarNinetyOne
