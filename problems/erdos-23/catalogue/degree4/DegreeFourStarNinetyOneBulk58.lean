import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B116 : AdjMatrix 9 := paddedMatrix 9 66667620785388314313246
private def tag116 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101612, [0, 6, 5, 1, 2, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (473163, [0, 2, 3, 4, 1, 6, 7]), (481355, [0, 2, 3, 1, 4, 6, 8]), (481355, [0, 2, 3, 1, 4, 7, 8])]
  | _ => []

private theorem pad116 : checkPaddedMatrix 9 3885893707 66667620785388314313246 = true := by decide +kernel
private theorem tagOK116 : checkTags B116 models tag116 = true := by decide +kernel
private theorem deg116 : degree B116 0 = 4 := by decide +kernel
private theorem score116 : evalTaggedGroups groups B116 tag116 = -714342999191885487831168 := by decide +kernel

theorem checked116 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 116))) < 0 := by
  change evalPreparedRows rows (matrix 9 3885893707) < 0
  have eq : B116 = matrix 9 3885893707 := paddedMatrix_eq pad116
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B116 tag116 deg116 modelsChecked tagOK116, score116]
  decide +kernel

private def B117 : AdjMatrix 9 := paddedMatrix 9 66742770298469623398942
private def tag117 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33955, [0, 2, 3, 5, 7, 1, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (34028, [0, 6, 7, 2, 3, 1, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36070, [0, 8, 2, 7, 1, 3, 4])]
  | _ => []

private theorem pad117 : checkPaddedMatrix 9 3900973131 66742770298469623398942 = true := by decide +kernel
private theorem tagOK117 : checkTags B117 models tag117 = true := by decide +kernel
private theorem deg117 : degree B117 0 = 4 := by decide +kernel
private theorem score117 : evalTaggedGroups groups B117 tag117 = -14103234765936022983724368 := by decide +kernel

theorem checked117 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 117))) < 0 := by
  change evalPreparedRows rows (matrix 9 3900973131) < 0
  have eq : B117 = matrix 9 3900973131 := paddedMatrix_eq pad117
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B117 tag117 deg117 modelsChecked tagOK117, score117]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B118 : AdjMatrix 9 := paddedMatrix 9 66761505066207003755038
private def tag118 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 3, 4, 2]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101752, [0, 8, 6, 3, 4, 1, 2]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad118 : checkPaddedMatrix 9 3905685579 66761505066207003755038 = true := by decide +kernel
private theorem tagOK118 : checkTags B118 models tag118 = true := by decide +kernel
private theorem deg118 : degree B118 0 = 4 := by decide +kernel
private theorem score118 : evalTaggedGroups groups B118 tag118 = -9474565858357594800215232 := by decide +kernel

theorem checked118 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 118))) < 0 := by
  change evalPreparedRows rows (matrix 9 3905685579) < 0
  have eq : B118 = matrix 9 3905685579 := paddedMatrix_eq pad118
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B118 tag118 deg118 modelsChecked tagOK118, score118]
  decide +kernel

private def B119 : AdjMatrix 9 := paddedMatrix 9 66761505277317531238942
private def tag119 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 3, 6, 4, 5, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101752, [0, 8, 6, 3, 4, 1, 2]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad119 : checkPaddedMatrix 9 3905691723 66761505277317531238942 = true := by decide +kernel
private theorem tagOK119 : checkTags B119 models tag119 = true := by decide +kernel
private theorem deg119 : degree B119 0 = 4 := by decide +kernel
private theorem score119 : evalTaggedGroups groups B119 tag119 = -8355790675152430322861376 := by decide +kernel

theorem checked119 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 119))) < 0 := by
  change evalPreparedRows rows (matrix 9 3905691723) < 0
  have eq : B119 = matrix 9 3905691723 := paddedMatrix_eq pad119
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B119 tag119 deg119 modelsChecked tagOK119, score119]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B120 : AdjMatrix 9 := paddedMatrix 9 66762083778759120863774
private def tag120 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101752, [0, 8, 6, 3, 4, 1, 2]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad120 : checkPaddedMatrix 9 3906734155 66762083778759120863774 = true := by decide +kernel
private theorem tagOK120 : checkTags B120 models tag120 = true := by decide +kernel
private theorem deg120 : degree B120 0 = 4 := by decide +kernel
private theorem score120 : evalTaggedGroups groups B120 tag120 = -3915789115624484655157848 := by decide +kernel

theorem checked120 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 120))) < 0 := by
  change evalPreparedRows rows (matrix 9 3906734155) < 0
  have eq : B120 = matrix 9 3906734155 := paddedMatrix_eq pad120
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B120 tag120 deg120 modelsChecked tagOK120, score120]
  decide +kernel

private def B121 : AdjMatrix 9 := paddedMatrix 9 66779591517921050247710
private def tag121 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34028, [0, 7, 6, 2, 3, 1, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad121 : checkPaddedMatrix 9 3909224523 66779591517921050247710 = true := by decide +kernel
private theorem tagOK121 : checkTags B121 models tag121 = true := by decide +kernel
private theorem deg121 : degree B121 0 = 4 := by decide +kernel
private theorem score121 : evalTaggedGroups groups B121 tag121 = -336848392544908685429664 := by decide +kernel

theorem checked121 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 121))) < 0 := by
  change evalPreparedRows rows (matrix 9 3909224523) < 0
  have eq : B121 = matrix 9 3909224523 := paddedMatrix_eq pad121
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B121 tag121 deg121 modelsChecked tagOK121, score121]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B122 : AdjMatrix 9 := paddedMatrix 9 67019475822433085620766
private def tag122 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (34028, [0, 5, 7, 1, 2, 3, 4]), (36070, [0, 8, 2, 5, 1, 3, 4]), (34028, [0, 6, 7, 1, 3, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36070, [0, 8, 1, 7, 2, 3, 4])]
  | _ => []

private theorem pad122 : checkPaddedMatrix 9 3963883595 67019475822433085620766 = true := by decide +kernel
private theorem tagOK122 : checkTags B122 models tag122 = true := by decide +kernel
private theorem deg122 : degree B122 0 = 4 := by decide +kernel
private theorem score122 : evalTaggedGroups groups B122 tag122 = -5585780518977372414085584 := by decide +kernel

theorem checked122 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 122))) < 0 := by
  change evalPreparedRows rows (matrix 9 3963883595) < 0
  have eq : B122 = matrix 9 3963883595 := paddedMatrix_eq pad122
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B122 tag122 deg122 modelsChecked tagOK122, score122]
  decide +kernel

private def B123 : AdjMatrix 9 := paddedMatrix 9 67037922707248603595294
private def tag123 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (34028, [0, 5, 7, 2, 3, 1, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (34028, [0, 6, 7, 2, 3, 1, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36070, [0, 8, 2, 7, 1, 3, 4])]
  | _ => []

private theorem pad123 : checkPaddedMatrix 9 3968081995 67037922707248603595294 = true := by decide +kernel
private theorem tagOK123 : checkTags B123 models tag123 = true := by decide +kernel
private theorem deg123 : degree B123 0 = 4 := by decide +kernel
private theorem score123 : evalTaggedGroups groups B123 tag123 = -11861832648167592844669488 := by decide +kernel

theorem checked123 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 123))) < 0 := by
  change evalPreparedRows rows (matrix 9 3968081995) < 0
  have eq : B123 = matrix 9 3968081995 := paddedMatrix_eq pad123
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B123 tag123 deg123 modelsChecked tagOK123, score123]
  decide +kernel

end DegreeFourStarNinetyOne
