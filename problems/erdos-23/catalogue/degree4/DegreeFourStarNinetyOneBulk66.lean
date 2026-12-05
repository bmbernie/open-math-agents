import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B132 : AdjMatrix 9 := paddedMatrix 9 85094938586460199567902
private def tag132 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 4, 2, 3])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (33965, [0, 1, 8, 4, 5, 2, 3]), (36216, [0, 7, 6, 1, 2, 3, 4]), (36216, [0, 8, 6, 1, 2, 4, 3]), (36216, [0, 8, 7, 1, 3, 4, 2])]
  | _ => []

private theorem pad132 : checkPaddedMatrix 9 4853008459 85094938586460199567902 = true := by decide +kernel
private theorem tagOK132 : checkTags B132 models tag132 = true := by decide +kernel
private theorem deg132 : degree B132 0 = 4 := by decide +kernel
private theorem score132 : evalTaggedGroups groups B132 tag132 = -336850064019672283385712 := by decide +kernel

theorem checked132 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 132))) < 0 := by
  change evalPreparedRows rows (matrix 9 4853008459) < 0
  have eq : B132 = matrix 9 4853008459 := paddedMatrix_eq pad132
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B132 tag132 deg132 modelsChecked tagOK132, score132]
  decide +kernel

private def B133 : AdjMatrix 9 := paddedMatrix 9 85168941748714094445086
private def tag133 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 4, 2, 3])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (33965, [0, 1, 8, 4, 5, 2, 3]), (34227, [0, 1, 4, 6, 7, 2, 3]), (34227, [0, 1, 4, 6, 8, 2, 3]), (34227, [0, 1, 4, 7, 8, 2, 3])]
  | _ => []

private theorem pad133 : checkPaddedMatrix 9 4870178891 85168941748714094445086 = true := by decide +kernel
private theorem tagOK133 : checkTags B133 models tag133 = true := by decide +kernel
private theorem deg133 : degree B133 0 = 4 := by decide +kernel
private theorem score133 : evalTaggedGroups groups B133 tag133 = -3264979285892103885081936 := by decide +kernel

theorem checked133 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 133))) < 0 := by
  change evalPreparedRows rows (matrix 9 4870178891) < 0
  have eq : B133 = matrix 9 4870178891 := paddedMatrix_eq pad133
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B133 tag133 deg133 modelsChecked tagOK133, score133]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B134 : AdjMatrix 9 := paddedMatrix 9 94558118296273300013598
private def tag134 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (36066, [0, 8, 1, 5, 2, 4, 3]), (36216, [0, 7, 6, 2, 1, 3, 4]), (36216, [0, 8, 6, 2, 1, 4, 3]), (36216, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad134 : checkPaddedMatrix 9 5394073675 94558118296273300013598 = true := by decide +kernel
private theorem tagOK134 : checkTags B134 models tag134 = true := by decide +kernel
private theorem deg134 : degree B134 0 = 4 := by decide +kernel
private theorem score134 : evalTaggedGroups groups B134 tag134 = -336853001915295746335920 := by decide +kernel

theorem checked134 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 134))) < 0 := by
  change evalPreparedRows rows (matrix 9 5394073675) < 0
  have eq : B134 = matrix 9 5394073675 := paddedMatrix_eq pad134
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B134 tag134 deg134 modelsChecked tagOK134, score134]
  decide +kernel

private def B135 : AdjMatrix 9 := paddedMatrix 9 94558298655766952018462
private def tag135 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33965, [0, 3, 7, 2, 5, 1, 4]), (36066, [0, 8, 3, 5, 2, 4, 1]), (36066, [0, 7, 4, 6, 2, 3, 1]), (33965, [0, 4, 8, 2, 6, 1, 3]), (36216, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad135 : checkPaddedMatrix 9 5394407499 94558298655766952018462 = true := by decide +kernel
private theorem tagOK135 : checkTags B135 models tag135 = true := by decide +kernel
private theorem deg135 : degree B135 0 = 4 := by decide +kernel
private theorem score135 : evalTaggedGroups groups B135 tag135 = -336850915876629140858688 := by decide +kernel

theorem checked135 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 135))) < 0 := by
  change evalPreparedRows rows (matrix 9 5394407499) < 0
  have eq : B135 = matrix 9 5394407499 := paddedMatrix_eq pad135
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B135 tag135 deg135 modelsChecked tagOK135, score135]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B136 : AdjMatrix 9 := paddedMatrix 9 94558877368319069127198
private def tag136 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33965, [0, 3, 7, 2, 5, 1, 4]), (36066, [0, 8, 3, 5, 2, 4, 1]), (36066, [0, 7, 4, 6, 2, 3, 1]), (33965, [0, 4, 8, 2, 6, 1, 3]), (36216, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad136 : checkPaddedMatrix 9 5395456075 94558877368319069127198 = true := by decide +kernel
private theorem tagOK136 : checkTags B136 models tag136 = true := by decide +kernel
private theorem deg136 : degree B136 0 = 4 := by decide +kernel
private theorem score136 : evalTaggedGroups groups B136 tag136 = -336856916175983864621568 := by decide +kernel

theorem checked136 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 136))) < 0 := by
  change evalPreparedRows rows (matrix 9 5395456075) < 0
  have eq : B136 = matrix 9 5395456075 := paddedMatrix_eq pad136
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B136 tag136 deg136 modelsChecked tagOK136, score136]
  decide +kernel

private def B137 : AdjMatrix 9 := paddedMatrix 9 94613495060859132903966
private def tag137 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36066, [0, 8, 3, 6, 2, 4, 1]), (36216, [0, 8, 7, 4, 1, 2, 3])]
  | _ => []

private theorem pad137 : checkPaddedMatrix 9 5406736459 94613495060859132903966 = true := by decide +kernel
private theorem tagOK137 : checkTags B137 models tag137 = true := by decide +kernel
private theorem deg137 : degree B137 0 = 4 := by decide +kernel
private theorem score137 : evalTaggedGroups groups B137 tag137 = -336851451328844751368256 := by decide +kernel

theorem checked137 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 137))) < 0 := by
  change evalPreparedRows rows (matrix 9 5406736459) < 0
  have eq : B137 = matrix 9 5406736459 := paddedMatrix_eq pad137
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B137 tag137 deg137 modelsChecked tagOK137, score137]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B138 : AdjMatrix 9 := paddedMatrix 9 94613783577112602804766
private def tag138 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (36216, [0, 5, 7, 4, 1, 3, 2]), (36216, [0, 5, 8, 4, 2, 3, 1]), (36216, [0, 6, 7, 4, 1, 3, 2]), (36216, [0, 6, 8, 4, 2, 3, 1]), (36216, [0, 8, 7, 4, 1, 2, 3])]
  | _ => []

private theorem pad138 : checkPaddedMatrix 9 5407268939 94613783577112602804766 = true := by decide +kernel
private theorem tagOK138 : checkTags B138 models tag138 = true := by decide +kernel
private theorem deg138 : degree B138 0 = 4 := by decide +kernel
private theorem score138 : evalTaggedGroups groups B138 tag138 = -336852280665559046418624 := by decide +kernel

theorem checked138 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 138))) < 0 := by
  change evalPreparedRows rows (matrix 9 5407268939) < 0
  have eq : B138 = matrix 9 5407268939 := paddedMatrix_eq pad138
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B138 tag138 deg138 modelsChecked tagOK138, score138]
  decide +kernel

private def B139 : AdjMatrix 9 := paddedMatrix 9 94614073773411250012702
private def tag139 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36066, [0, 8, 3, 6, 2, 4, 1]), (36216, [0, 8, 7, 4, 1, 2, 3])]
  | _ => []

private theorem pad139 : checkPaddedMatrix 9 5407785035 94614073773411250012702 = true := by decide +kernel
private theorem tagOK139 : checkTags B139 models tag139 = true := by decide +kernel
private theorem deg139 : degree B139 0 = 4 := by decide +kernel
private theorem score139 : evalTaggedGroups groups B139 tag139 = -336854610197773507526976 := by decide +kernel

theorem checked139 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 139))) < 0 := by
  change evalPreparedRows rows (matrix 9 5407785035) < 0
  have eq : B139 = matrix 9 5407785035 := paddedMatrix_eq pad139
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B139 tag139 deg139 modelsChecked tagOK139, score139]
  decide +kernel

end DegreeFourStarNinetyOne
