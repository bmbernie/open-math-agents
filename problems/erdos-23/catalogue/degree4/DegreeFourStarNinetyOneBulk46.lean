import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B92 : AdjMatrix 9 := paddedMatrix 9 66316441486156758499870
private def tag92 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 4, 3]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 4, 3]), (36344, [0, 7, 5, 1, 2, 4, 3]), (36344, [0, 8, 5, 1, 2, 3, 4]), (473163, [0, 1, 2, 4, 3, 6, 7]), (481355, [0, 1, 2, 3, 4, 6, 8]), (481355, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad92 : checkPaddedMatrix 9 3804960843 66316441486156758499870 = true := by decide +kernel
private theorem tagOK92 : checkTags B92 models tag92 = true := by decide +kernel
private theorem deg92 : degree B92 0 = 4 := by decide +kernel
private theorem score92 : evalTaggedGroups groups B92 tag92 = -5257473571820150467148160 := by decide +kernel

theorem checked92 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 92))) < 0 := by
  change evalPreparedRows rows (matrix 9 3804960843) < 0
  have eq : B92 = matrix 9 3804960843 := paddedMatrix_eq pad92
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B92 tag92 deg92 modelsChecked tagOK92, score92]
  decide +kernel

private def B93 : AdjMatrix 9 := paddedMatrix 9 66334636094652038906398
private def tag93 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33965, [0, 3, 7, 4, 5, 1, 2]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 3, 7, 4, 6, 1, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad93 : checkPaddedMatrix 9 3808698443 66334636094652038906398 = true := by decide +kernel
private theorem tagOK93 : checkTags B93 models tag93 = true := by decide +kernel
private theorem deg93 : degree B93 0 = 4 := by decide +kernel
private theorem score93 : evalTaggedGroups groups B93 tag93 = -8514730355821037201256480 := by decide +kernel

theorem checked93 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 93))) < 0 := by
  change evalPreparedRows rows (matrix 9 3808698443) < 0
  have eq : B93 = matrix 9 3808698443 := paddedMatrix_eq pad93
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B93 tag93 deg93 modelsChecked tagOK93, score93]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B94 : AdjMatrix 9 := paddedMatrix 9 66334852060713098560030
private def tag94 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 4, 3]), (36066, [0, 7, 1, 5, 3, 4, 2]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101752, [0, 8, 6, 2, 4, 1, 3]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad94 : checkPaddedMatrix 9 3809085515 66334852060713098560030 = true := by decide +kernel
private theorem tagOK94 : checkTags B94 models tag94 = true := by decide +kernel
private theorem deg94 : degree B94 0 = 4 := by decide +kernel
private theorem score94 : evalTaggedGroups groups B94 tag94 = -4816309868533097269514208 := by decide +kernel

theorem checked94 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 94))) < 0 := by
  change evalPreparedRows rows (matrix 9 3809085515) < 0
  have eq : B94 = matrix 9 3809085515 := paddedMatrix_eq pad94
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B94 tag94 deg94 modelsChecked tagOK94, score94]
  decide +kernel

private def B95 : AdjMatrix 9 := paddedMatrix 9 66334852625862075236894
private def tag95 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 1, 2, 3]), (36216, [0, 7, 5, 4, 1, 3, 2]), (101752, [0, 8, 5, 1, 4, 2, 3]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101752, [0, 8, 6, 2, 4, 1, 3]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad95 : checkPaddedMatrix 9 3809101899 66334852625862075236894 = true := by decide +kernel
private theorem tagOK95 : checkTags B95 models tag95 = true := by decide +kernel
private theorem deg95 : degree B95 0 = 4 := by decide +kernel
private theorem score95 : evalTaggedGroups groups B95 tag95 = -336855668458443558453360 := by decide +kernel

theorem checked95 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 95))) < 0 := by
  change evalPreparedRows rows (matrix 9 3809101899) < 0
  have eq : B95 = matrix 9 3809101899 := paddedMatrix_eq pad95
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B95 tag95 deg95 modelsChecked tagOK95, score95]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B96 : AdjMatrix 9 := paddedMatrix 9 66334924118315709645342
private def tag96 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 3, 4, 2]), (36066, [0, 7, 1, 5, 3, 4, 2]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101752, [0, 8, 6, 3, 4, 1, 2]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad96 : checkPaddedMatrix 9 3809216587 66334924118315709645342 = true := by decide +kernel
private theorem tagOK96 : checkTags B96 models tag96 = true := by decide +kernel
private theorem deg96 : degree B96 0 = 4 := by decide +kernel
private theorem score96 : evalTaggedGroups groups B96 tag96 = -336854630961888690813120 := by decide +kernel

theorem checked96 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 96))) < 0 := by
  change evalPreparedRows rows (matrix 9 3809216587) < 0
  have eq : B96 = matrix 9 3809216587 := paddedMatrix_eq pad96
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B96 tag96 deg96 modelsChecked tagOK96, score96]
  decide +kernel

private def B97 : AdjMatrix 9 := paddedMatrix 9 66334924894575213806110
private def tag97 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (34227, [0, 3, 4, 5, 7, 1, 2]), (101752, [0, 8, 5, 3, 4, 1, 2]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101752, [0, 8, 6, 3, 4, 1, 2]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad97 : checkPaddedMatrix 9 3809239115 66334924894575213806110 = true := by decide +kernel
private theorem tagOK97 : checkTags B97 models tag97 = true := by decide +kernel
private theorem deg97 : degree B97 0 = 4 := by decide +kernel
private theorem score97 : evalTaggedGroups groups B97 tag97 = -9380825716666607825302800 := by decide +kernel

theorem checked97 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 97))) < 0 := by
  change evalPreparedRows rows (matrix 9 3809239115) < 0
  have eq : B97 = matrix 9 3809239115 := paddedMatrix_eq pad97
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B97 tag97 deg97 modelsChecked tagOK97, score97]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B98 : AdjMatrix 9 := paddedMatrix 9 66371818241980891529758
private def tag98 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36344, [0, 7, 5, 2, 4, 3, 1]), (101752, [0, 8, 5, 2, 4, 1, 3]), (36344, [0, 7, 6, 3, 4, 2, 1]), (101752, [0, 8, 6, 3, 4, 1, 2]), (481355, [0, 2, 3, 1, 4, 7, 8])]
  | _ => []

private theorem pad98 : checkPaddedMatrix 9 3817623627 66371818241980891529758 = true := by decide +kernel
private theorem tagOK98 : checkTags B98 models tag98 = true := by decide +kernel
private theorem deg98 : degree B98 0 = 4 := by decide +kernel
private theorem score98 : evalTaggedGroups groups B98 tag98 = -3278389551110523370193040 := by decide +kernel

theorem checked98 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 98))) < 0 := by
  change evalPreparedRows rows (matrix 9 3817623627) < 0
  have eq : B98 = matrix 9 3817623627 := paddedMatrix_eq pad98
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B98 tag98 deg98 modelsChecked tagOK98, score98]
  decide +kernel

private def B99 : AdjMatrix 9 := paddedMatrix 9 66463695740351782781470
private def tag99 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 5, 6, 1, 4]), (36076, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 1, 6, 3, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad99 : checkPaddedMatrix 9 3837927499 66463695740351782781470 = true := by decide +kernel
private theorem tagOK99 : checkTags B99 models tag99 = true := by decide +kernel
private theorem deg99 : degree B99 0 = 4 := by decide +kernel
private theorem score99 : evalTaggedGroups groups B99 tag99 = -336851187420092734272240 := by decide +kernel

theorem checked99 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 99))) < 0 := by
  change evalPreparedRows rows (matrix 9 3837927499) < 0
  have eq : B99 = matrix 9 3837927499 := paddedMatrix_eq pad99
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B99 tag99 deg99 modelsChecked tagOK99, score99]
  decide +kernel

end DegreeFourStarNinetyOne
