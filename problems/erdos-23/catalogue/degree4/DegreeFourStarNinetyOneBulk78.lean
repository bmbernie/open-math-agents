import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B156 : AdjMatrix 9 := paddedMatrix 9 113429174007298255028766
private def tag156 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (33965, [0, 4, 8, 3, 5, 1, 2]), (33965, [0, 3, 7, 1, 6, 2, 4]), (33965, [0, 3, 8, 4, 6, 1, 2]), (36216, [0, 8, 7, 3, 1, 4, 2])]
  | _ => []

private theorem pad156 : checkPaddedMatrix 9 6463701067 113429174007298255028766 = true := by decide +kernel
private theorem tagOK156 : checkTags B156 models tag156 = true := by decide +kernel
private theorem deg156 : degree B156 0 = 4 := by decide +kernel
private theorem score156 : evalTaggedGroups groups B156 tag156 = -336848616407648099515824 := by decide +kernel

theorem checked156 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 156))) < 0 := by
  change evalPreparedRows rows (matrix 9 6463701067) < 0
  have eq : B156 = matrix 9 6463701067 := paddedMatrix_eq pad156
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B156 tag156 deg156 modelsChecked tagOK156, score156]
  decide +kernel

private def B157 : AdjMatrix 9 := paddedMatrix 9 113429752719850372137502
private def tag157 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (33965, [0, 4, 8, 3, 5, 1, 2]), (33965, [0, 3, 7, 1, 6, 2, 4]), (33965, [0, 3, 8, 4, 6, 1, 2]), (36216, [0, 8, 7, 3, 1, 4, 2])]
  | _ => []

private theorem pad157 : checkPaddedMatrix 9 6464749643 113429752719850372137502 = true := by decide +kernel
private theorem tagOK157 : checkTags B157 models tag157 = true := by decide +kernel
private theorem deg157 : degree B157 0 = 4 := by decide +kernel
private theorem score157 : evalTaggedGroups groups B157 tag157 = -336857148714791422158624 := by decide +kernel

theorem checked157 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 157))) < 0 := by
  change evalPreparedRows rows (matrix 9 6464749643) < 0
  have eq : B157 = matrix 9 6464749643 := paddedMatrix_eq pad157
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B157 tag157 deg157 modelsChecked tagOK157, score157]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B158 : AdjMatrix 9 := paddedMatrix 9 113521479299259571651102
private def tag158 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36066, [0, 8, 1, 5, 3, 4, 2]), (36216, [0, 7, 6, 2, 3, 4, 1]), (36216, [0, 8, 6, 3, 2, 4, 1]), (36216, [0, 8, 7, 4, 2, 3, 1])]
  | _ => []

private theorem pad158 : checkPaddedMatrix 9 6484789323 113521479299259571651102 = true := by decide +kernel
private theorem tagOK158 : checkTags B158 models tag158 = true := by decide +kernel
private theorem deg158 : degree B158 0 = 4 := by decide +kernel
private theorem score158 : evalTaggedGroups groups B158 tag158 = -336854217394889379325008 := by decide +kernel

theorem checked158 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 158))) < 0 := by
  change evalPreparedRows rows (matrix 9 6484789323) < 0
  have eq : B158 = matrix 9 6484789323 := paddedMatrix_eq pad158
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B158 tag158 deg158 modelsChecked tagOK158, score158]
  decide +kernel

private def B159 : AdjMatrix 9 := paddedMatrix 9 113521551856023281861150
private def tag159 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 2, 5, 1, 3]), (33965, [0, 4, 8, 3, 5, 1, 2]), (33965, [0, 4, 7, 2, 6, 1, 3]), (33965, [0, 4, 8, 3, 6, 1, 2]), (36216, [0, 8, 7, 4, 2, 3, 1])]
  | _ => []

private theorem pad159 : checkPaddedMatrix 9 6484934731 113521551856023281861150 = true := by decide +kernel
private theorem tagOK159 : checkTags B159 models tag159 = true := by decide +kernel
private theorem deg159 : degree B159 0 = 4 := by decide +kernel
private theorem score159 : evalTaggedGroups groups B159 tag159 = -336845056758440440337856 := by decide +kernel

theorem checked159 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 159))) < 0 := by
  change evalPreparedRows rows (matrix 9 6484934731) < 0
  have eq : B159 = matrix 9 6484934731 := paddedMatrix_eq pad159
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B159 tag159 deg159 modelsChecked tagOK159, score159]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B160 : AdjMatrix 9 := paddedMatrix 9 113522058011811688759838
private def tag160 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36066, [0, 8, 1, 5, 3, 4, 2]), (36216, [0, 7, 6, 2, 3, 4, 1]), (36216, [0, 8, 6, 3, 2, 4, 1]), (36216, [0, 8, 7, 4, 2, 3, 1])]
  | _ => []

private theorem pad160 : checkPaddedMatrix 9 6485837899 113522058011811688759838 = true := by decide +kernel
private theorem tagOK160 : checkTags B160 models tag160 = true := by decide +kernel
private theorem deg160 : degree B160 0 = 4 := by decide +kernel
private theorem score160 : evalTaggedGroups groups B160 tag160 = -16451754327766494156294576 := by decide +kernel

theorem checked160 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 160))) < 0 := by
  change evalPreparedRows rows (matrix 9 6485837899) < 0
  have eq : B160 = matrix 9 6485837899 := paddedMatrix_eq pad160
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B160 tag160 deg160 modelsChecked tagOK160, score160]
  decide +kernel

private def B161 : AdjMatrix 9 := paddedMatrix 9 113558445060518142280222
private def tag161 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33965, [0, 3, 7, 4, 5, 1, 2]), (33965, [0, 3, 8, 4, 5, 1, 2]), (33965, [0, 4, 7, 3, 6, 1, 2]), (33965, [0, 4, 8, 3, 6, 1, 2]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad161 : checkPaddedMatrix 9 6493315147 113558445060518142280222 = true := by decide +kernel
private theorem tagOK161 : checkTags B161 models tag161 = true := by decide +kernel
private theorem deg161 : degree B161 0 = 4 := by decide +kernel
private theorem score161 : evalTaggedGroups groups B161 tag161 = -336847516157951271089856 := by decide +kernel

theorem checked161 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 161))) < 0 := by
  change evalPreparedRows rows (matrix 9 6493315147) < 0
  have eq : B161 = matrix 9 6493315147 := paddedMatrix_eq pad161
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B161 tag161 deg161 modelsChecked tagOK161, score161]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B162 : AdjMatrix 9 := paddedMatrix 9 113558445344187847279134
private def tag162 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 3, 5, 1, 2]), (33965, [0, 4, 8, 3, 5, 1, 2]), (33965, [0, 4, 7, 3, 6, 1, 2]), (33965, [0, 4, 8, 3, 6, 1, 2]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad162 : checkPaddedMatrix 9 6493323339 113558445344187847279134 = true := by decide +kernel
private theorem tagOK162 : checkTags B162 models tag162 = true := by decide +kernel
private theorem deg162 : degree B162 0 = 4 := by decide +kernel
private theorem score162 : evalTaggedGroups groups B162 tag162 = -336846269542304139162048 := by decide +kernel

theorem checked162 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 162))) < 0 := by
  change evalPreparedRows rows (matrix 9 6493323339) < 0
  have eq : B162 = matrix 9 6493323339 := paddedMatrix_eq pad162
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B162 tag162 deg162 modelsChecked tagOK162, score162]
  decide +kernel

private def B163 : AdjMatrix 9 := paddedMatrix 9 113558517258849693729310
private def tag163 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 3, 1, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 3, 4, 1, 2])]
  | 6 => [(36216, [0, 6, 5, 2, 3, 4, 1]), (36216, [0, 7, 5, 3, 2, 4, 1]), (36216, [0, 8, 5, 3, 2, 4, 1]), (36216, [0, 7, 6, 4, 2, 3, 1]), (36216, [0, 8, 6, 4, 2, 3, 1]), (34227, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad163 : checkPaddedMatrix 9 6493450315 113558517258849693729310 = true := by decide +kernel
private theorem tagOK163 : checkTags B163 models tag163 = true := by decide +kernel
private theorem deg163 : degree B163 0 = 4 := by decide +kernel
private theorem score163 : evalTaggedGroups groups B163 tag163 = -10315120982866835795019648 := by decide +kernel

theorem checked163 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 163))) < 0 := by
  change evalPreparedRows rows (matrix 9 6493450315) < 0
  have eq : B163 = matrix 9 6493450315 := paddedMatrix_eq pad163
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B163 tag163 deg163 modelsChecked tagOK163, score163]
  decide +kernel

end DegreeFourStarNinetyOne
