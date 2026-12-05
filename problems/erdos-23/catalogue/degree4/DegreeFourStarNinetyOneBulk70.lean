import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B140 : AdjMatrix 9 := paddedMatrix 9 94631905281347051373086
private def tag140 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36066, [0, 8, 1, 5, 2, 4, 3]), (36216, [0, 7, 6, 2, 1, 4, 3]), (36216, [0, 8, 6, 2, 1, 4, 3]), (34227, [0, 2, 4, 7, 8, 1, 3])]
  | _ => []

private theorem pad140 : checkPaddedMatrix 9 5410850891 94631905281347051373086 = true := by decide +kernel
private theorem tagOK140 : checkTags B140 models tag140 = true := by decide +kernel
private theorem deg140 : degree B140 0 = 4 := by decide +kernel
private theorem score140 : evalTaggedGroups groups B140 tag140 = -8648646753775809950588736 := by decide +kernel

theorem checked140 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 140))) < 0 := by
  change evalPreparedRows rows (matrix 9 5410850891) < 0
  have eq : B140 = matrix 9 5410850891 := paddedMatrix_eq pad140
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B140 tag140 deg140 modelsChecked tagOK140, score140]
  decide +kernel

private def B141 : AdjMatrix 9 := paddedMatrix 9 94631941804932875944478
private def tag141 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 2, 5, 1, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36066, [0, 7, 3, 6, 2, 4, 1]), (36066, [0, 8, 3, 6, 2, 4, 1]), (34227, [0, 2, 4, 7, 8, 1, 3])]
  | _ => []

private theorem pad141 : checkPaddedMatrix 9 5410930763 94631941804932875944478 = true := by decide +kernel
private theorem tagOK141 : checkTags B141 models tag141 = true := by decide +kernel
private theorem deg141 : degree B141 0 = 4 := by decide +kernel
private theorem score141 : evalTaggedGroups groups B141 tag141 = -336852891968163432475392 := by decide +kernel

theorem checked141 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 141))) < 0 := by
  change evalPreparedRows rows (matrix 9 5410930763) < 0
  have eq : B141 = matrix 9 5410930763 := paddedMatrix_eq pad141
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B141 tag141 deg141 modelsChecked tagOK141, score141]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B142 : AdjMatrix 9 := paddedMatrix 9 94632520517484993053214
private def tag142 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 2, 5, 1, 3]), (33965, [0, 4, 8, 2, 5, 1, 3]), (36066, [0, 7, 3, 6, 2, 4, 1]), (36066, [0, 8, 3, 6, 2, 4, 1]), (34227, [0, 2, 4, 7, 8, 1, 3])]
  | _ => []

private theorem pad142 : checkPaddedMatrix 9 5411979339 94632520517484993053214 = true := by decide +kernel
private theorem tagOK142 : checkTags B142 models tag142 = true := by decide +kernel
private theorem deg142 : degree B142 0 = 4 := by decide +kernel
private theorem score142 : evalTaggedGroups groups B142 tag142 = -336854606412032227573632 := by decide +kernel

theorem checked142 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 142))) < 0 := by
  change evalPreparedRows rows (matrix 9 5411979339) < 0
  have eq : B142 = matrix 9 5411979339 := paddedMatrix_eq pad142
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B142 tag142 deg142 modelsChecked tagOK142, score142]
  decide +kernel

private def B143 : AdjMatrix 9 := paddedMatrix 9 94669123033091407102494
private def tag143 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(36066, [0, 6, 1, 5, 3, 4, 2]), (36066, [0, 7, 1, 5, 3, 4, 2]), (36066, [0, 8, 1, 5, 2, 4, 3]), (34227, [0, 3, 4, 6, 7, 1, 2]), (36216, [0, 6, 8, 4, 2, 3, 1]), (36216, [0, 7, 8, 4, 2, 3, 1])]
  | _ => []

private theorem pad143 : checkPaddedMatrix 9 5419829323 94669123033091407102494 = true := by decide +kernel
private theorem tagOK143 : checkTags B143 models tag143 = true := by decide +kernel
private theorem deg143 : degree B143 0 = 4 := by decide +kernel
private theorem score143 : evalTaggedGroups groups B143 tag143 = -5626079357751517926280320 := by decide +kernel

theorem checked143 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 143))) < 0 := by
  change evalPreparedRows rows (matrix 9 5419829323) < 0
  have eq : B143 = matrix 9 5419829323 := paddedMatrix_eq pad143
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B143 tag143 deg143 modelsChecked tagOK143, score143]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B144 : AdjMatrix 9 := paddedMatrix 9 104021298006086300189214
private def tag144 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36070, [0, 7, 1, 5, 2, 3, 4]), (36070, [0, 8, 1, 5, 2, 4, 3]), (36344, [0, 7, 6, 1, 2, 3, 4]), (36344, [0, 8, 6, 1, 2, 4, 3]), (481355, [0, 1, 2, 3, 4, 8, 7])]
  | _ => []

private theorem pad144 : checkPaddedMatrix 9 5935138891 104021298006086300189214 = true := by decide +kernel
private theorem tagOK144 : checkTags B144 models tag144 = true := by decide +kernel
private theorem deg144 : degree B144 0 = 4 := by decide +kernel
private theorem score144 : evalTaggedGroups groups B144 tag144 = -6818732601794933642760384 := by decide +kernel

theorem checked144 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 144))) < 0 := by
  change evalPreparedRows rows (matrix 9 5935138891) < 0
  have eq : B144 = matrix 9 5935138891 := paddedMatrix_eq pad144
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B144 tag144 deg144 modelsChecked tagOK144, score144]
  decide +kernel

private def B145 : AdjMatrix 9 := paddedMatrix 9 104021623045925594661406
private def tag145 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (101752, [0, 7, 5, 3, 4, 1, 2]), (101752, [0, 8, 5, 4, 3, 1, 2]), (101752, [0, 7, 6, 3, 4, 1, 2]), (101752, [0, 8, 6, 4, 3, 1, 2]), (481355, [0, 1, 2, 3, 4, 8, 7])]
  | _ => []

private theorem pad145 : checkPaddedMatrix 9 5935751243 104021623045925594661406 = true := by decide +kernel
private theorem tagOK145 : checkTags B145 models tag145 = true := by decide +kernel
private theorem deg145 : degree B145 0 = 4 := by decide +kernel
private theorem score145 : evalTaggedGroups groups B145 tag145 = -9416480948114723664279552 := by decide +kernel

theorem checked145 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 145))) < 0 := by
  change evalPreparedRows rows (matrix 9 5935751243) < 0
  have eq : B145 = matrix 9 5935751243 := paddedMatrix_eq pad145
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B145 tag145 deg145 modelsChecked tagOK145, score145]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B146 : AdjMatrix 9 := paddedMatrix 9 104095084991160051548702
private def tag146 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (36070, [0, 7, 1, 5, 2, 4, 3]), (36070, [0, 8, 1, 5, 2, 4, 3]), (36344, [0, 7, 6, 1, 2, 4, 3]), (36344, [0, 8, 6, 1, 2, 4, 3]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad146 : checkPaddedMatrix 9 5951916107 104095084991160051548702 = true := by decide +kernel
private theorem tagOK146 : checkTags B146 models tag146 = true := by decide +kernel
private theorem deg146 : degree B146 0 = 4 := by decide +kernel
private theorem score146 : evalTaggedGroups groups B146 tag146 = -4810748463342388011187584 := by decide +kernel

theorem checked146 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 146))) < 0 := by
  change evalPreparedRows rows (matrix 9 5951916107) < 0
  have eq : B146 = matrix 9 5951916107 := paddedMatrix_eq pad146
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B146 tag146 deg146 modelsChecked tagOK146, score146]
  decide +kernel

private def B147 : AdjMatrix 9 := paddedMatrix 9 104095085485940284031518
private def tag147 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36066, [0, 6, 4, 5, 1, 2, 3]), (36070, [0, 7, 4, 5, 1, 2, 3]), (36070, [0, 8, 4, 5, 1, 2, 3]), (36344, [0, 7, 6, 1, 2, 4, 3]), (36344, [0, 8, 6, 1, 2, 4, 3]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad147 : checkPaddedMatrix 9 5951930443 104095085485940284031518 = true := by decide +kernel
private theorem tagOK147 : checkTags B147 models tag147 = true := by decide +kernel
private theorem deg147 : degree B147 0 = 4 := by decide +kernel
private theorem score147 : evalTaggedGroups groups B147 tag147 = -2079368363119419723930912 := by decide +kernel

theorem checked147 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 147))) < 0 := by
  change evalPreparedRows rows (matrix 9 5951930443) < 0
  have eq : B147 = matrix 9 5951930443 := paddedMatrix_eq pad147
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B147 tag147 deg147 modelsChecked tagOK147, score147]
  decide +kernel

end DegreeFourStarNinetyOne
