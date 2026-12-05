import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B164 : AdjMatrix 9 := paddedMatrix 9 113558517542519398728222
private def tag164 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(34227, [0, 2, 4, 5, 6, 1, 3]), (36216, [0, 7, 5, 4, 2, 3, 1]), (36216, [0, 8, 5, 4, 2, 3, 1]), (36216, [0, 7, 6, 4, 2, 3, 1]), (36216, [0, 8, 6, 4, 2, 3, 1]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad164 : checkPaddedMatrix 9 6493458507 113558517542519398728222 = true := by decide +kernel
private theorem tagOK164 : checkTags B164 models tag164 = true := by decide +kernel
private theorem deg164 : degree B164 0 = 4 := by decide +kernel
private theorem score164 : evalTaggedGroups groups B164 tag164 = -336849819340871932792704 := by decide +kernel

theorem checked164 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 164))) < 0 := by
  change evalPreparedRows rows (matrix 9 6493458507) < 0
  have eq : B164 = matrix 9 6493458507 := paddedMatrix_eq pad164
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B164 tag164 deg164 modelsChecked tagOK164, score164]
  decide +kernel

private def B165 : AdjMatrix 9 := paddedMatrix 9 113558588964604280586782
private def tag165 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36066, [0, 6, 1, 5, 3, 4, 2]), (36066, [0, 7, 1, 5, 3, 4, 2]), (36066, [0, 8, 1, 5, 3, 4, 2]), (34227, [0, 3, 4, 6, 7, 1, 2]), (34227, [0, 3, 4, 6, 8, 1, 2]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad165 : checkPaddedMatrix 9 6493571147 113558588964604280586782 = true := by decide +kernel
private theorem tagOK165 : checkTags B165 models tag165 = true := by decide +kernel
private theorem deg165 : degree B165 0 = 4 := by decide +kernel
private theorem score165 : evalTaggedGroups groups B165 tag165 = -336857675573430239966352 := by decide +kernel

theorem checked165 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 165))) < 0 := by
  change evalPreparedRows rows (matrix 9 6493571147) < 0
  have eq : B165 = matrix 9 6493571147 := paddedMatrix_eq pad165
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B165 tag165 deg165 modelsChecked tagOK165, score165]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B166 : AdjMatrix 9 := paddedMatrix 9 113558589600122009813534
private def tag166 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36216, [0, 7, 5, 4, 2, 3, 1]), (36216, [0, 8, 5, 4, 2, 3, 1]), (34227, [0, 3, 4, 6, 7, 1, 2]), (34227, [0, 3, 4, 6, 8, 1, 2]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad166 : checkPaddedMatrix 9 6493589579 113558589600122009813534 = true := by decide +kernel
private theorem tagOK166 : checkTags B166 models tag166 = true := by decide +kernel
private theorem deg166 : degree B166 0 = 4 := by decide +kernel
private theorem score166 : evalTaggedGroups groups B166 tag166 = -336850925873143996909584 := by decide +kernel

theorem checked166 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 166))) < 0 := by
  change evalPreparedRows rows (matrix 9 6493589579) < 0
  have eq : B166 = matrix 9 6493589579 := paddedMatrix_eq pad166
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B166 tag166 deg166 modelsChecked tagOK166, score166]
  decide +kernel

private def B167 : AdjMatrix 9 := paddedMatrix 9 113558589740863784747550
private def tag167 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (34227, [0, 3, 4, 5, 7, 1, 2]), (34227, [0, 3, 4, 5, 8, 1, 2]), (34227, [0, 3, 4, 6, 7, 1, 2]), (34227, [0, 3, 4, 6, 8, 1, 2]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad167 : checkPaddedMatrix 9 6493593675 113558589740863784747550 = true := by decide +kernel
private theorem tagOK167 : checkTags B167 models tag167 = true := by decide +kernel
private theorem deg167 : degree B167 0 = 4 := by decide +kernel
private theorem score167 : evalTaggedGroups groups B167 tag167 = -17997995627868839674719744 := by decide +kernel

theorem checked167 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 167))) < 0 := by
  change evalPreparedRows rows (matrix 9 6493593675) < 0
  have eq : B167 = matrix 9 6493593675 := paddedMatrix_eq pad167
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B167 tag167 deg167 modelsChecked tagOK167, score167]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B168 : AdjMatrix 9 := paddedMatrix 9 113558951499976254177822
private def tag168 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 3, 4, 2]), (36066, [0, 8, 1, 5, 3, 4, 2]), (36216, [0, 7, 6, 3, 2, 4, 1]), (36216, [0, 8, 6, 3, 2, 4, 1]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad168 : checkPaddedMatrix 9 6494226507 113558951499976254177822 = true := by decide +kernel
private theorem tagOK168 : checkTags B168 models tag168 = true := by decide +kernel
private theorem deg168 : degree B168 0 = 4 := by decide +kernel
private theorem score168 : evalTaggedGroups groups B168 tag168 = -4372215164615499647093280 := by decide +kernel

theorem checked168 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 168))) < 0 := by
  change evalPreparedRows rows (matrix 9 6494226507) < 0
  have eq : B168 = matrix 9 6494226507 := paddedMatrix_eq pad168
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B168 tag168 deg168 modelsChecked tagOK168, score168]
  decide +kernel

private def B169 : AdjMatrix 9 := paddedMatrix 9 113559023773070259388958
private def tag169 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33965, [0, 3, 7, 4, 5, 1, 2]), (33965, [0, 3, 8, 4, 5, 1, 2]), (33965, [0, 4, 7, 3, 6, 1, 2]), (33965, [0, 4, 8, 3, 6, 1, 2]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad169 : checkPaddedMatrix 9 6494363723 113559023773070259388958 = true := by decide +kernel
private theorem tagOK169 : checkTags B169 models tag169 = true := by decide +kernel
private theorem deg169 : degree B169 0 = 4 := by decide +kernel
private theorem score169 : evalTaggedGroups groups B169 tag169 = -336852367394847415541568 := by decide +kernel

theorem checked169 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 169))) < 0 := by
  change evalPreparedRows rows (matrix 9 6494363723) < 0
  have eq : B169 = matrix 9 6494363723 := paddedMatrix_eq pad169
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B169 tag169 deg169 modelsChecked tagOK169, score169]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B170 : AdjMatrix 9 := paddedMatrix 9 122911088977438468145694
private def tag170 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (101752, [0, 7, 5, 3, 4, 1, 2]), (36344, [0, 8, 5, 3, 4, 1, 2]), (101752, [0, 7, 6, 3, 4, 1, 2]), (36344, [0, 8, 6, 3, 4, 1, 2]), (481355, [0, 1, 3, 2, 4, 8, 7])]
  | _ => []

private theorem pad170 : checkPaddedMatrix 9 7009493067 122911088977438468145694 = true := by decide +kernel
private theorem tagOK170 : checkTags B170 models tag170 = true := by decide +kernel
private theorem deg170 : degree B170 0 = 4 := by decide +kernel
private theorem score170 : evalTaggedGroups groups B170 tag170 = -3918242912685331071072384 := by decide +kernel

theorem checked170 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 170))) < 0 := by
  change evalPreparedRows rows (matrix 9 7009493067) < 0
  have eq : B170 = matrix 9 7009493067 := paddedMatrix_eq pad170
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B170 tag170 deg170 modelsChecked tagOK170, score170]
  decide +kernel

private def B171 : AdjMatrix 9 := paddedMatrix 9 122984695037869590823454
private def tag171 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(36070, [0, 6, 1, 5, 2, 3, 4]), (36070, [0, 7, 1, 5, 2, 4, 3]), (36070, [0, 8, 1, 5, 3, 4, 2]), (481355, [0, 1, 2, 3, 4, 7, 6]), (481355, [0, 1, 3, 2, 4, 8, 6]), (481355, [0, 1, 4, 2, 3, 8, 7])]
  | _ => []

private theorem pad171 : checkPaddedMatrix 9 7025920075 122984695037869590823454 = true := by decide +kernel
private theorem tagOK171 : checkTags B171 models tag171 = true := by decide +kernel
private theorem deg171 : degree B171 0 = 4 := by decide +kernel
private theorem score171 : evalTaggedGroups groups B171 tag171 = -5674074702156478276872192 := by decide +kernel

theorem checked171 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 171))) < 0 := by
  change evalPreparedRows rows (matrix 9 7025920075) < 0
  have eq : B171 = matrix 9 7025920075 := paddedMatrix_eq pad171
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B171 tag171 deg171 modelsChecked tagOK171, score171]
  decide +kernel

end DegreeFourStarNinetyOne
