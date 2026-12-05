import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B148 : AdjMatrix 9 := paddedMatrix 9 104095373366671746515486
private def tag148 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 4, 3]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 4, 3]), (36344, [0, 7, 5, 1, 2, 4, 3]), (36344, [0, 8, 5, 1, 2, 4, 3]), (473163, [0, 1, 2, 4, 3, 6, 7]), (473163, [0, 1, 2, 4, 3, 6, 8]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad148 : checkPaddedMatrix 9 5952444491 104095373366671746515486 = true := by decide +kernel
private theorem tagOK148 : checkTags B148 models tag148 = true := by decide +kernel
private theorem deg148 : degree B148 0 = 4 := by decide +kernel
private theorem score148 : evalTaggedGroups groups B148 tag148 = -336850739734050839073024 := by decide +kernel

theorem checked148 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 148))) < 0 := by
  change evalPreparedRows rows (matrix 9 5952444491) < 0
  have eq : B148 = matrix 9 5952444491 := paddedMatrix_eq pad148
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B148 tag148 deg148 modelsChecked tagOK148, score148]
  decide +kernel

private def B149 : AdjMatrix 9 := paddedMatrix 9 104095410030999346020894
private def tag149 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (101752, [0, 7, 5, 4, 3, 1, 2]), (101752, [0, 8, 5, 4, 3, 1, 2]), (101752, [0, 7, 6, 4, 3, 1, 2]), (101752, [0, 8, 6, 4, 3, 1, 2]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad149 : checkPaddedMatrix 9 5952528459 104095410030999346020894 = true := by decide +kernel
private theorem tagOK149 : checkTags B149 models tag149 = true := by decide +kernel
private theorem deg149 : degree B149 0 = 4 := by decide +kernel
private theorem score149 : evalTaggedGroups groups B149 tag149 = -3010099155085117614559680 := by decide +kernel

theorem checked149 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 149))) < 0 := by
  change evalPreparedRows rows (matrix 9 5952528459) < 0
  have eq : B149 = matrix 9 5952528459 := paddedMatrix_eq pad149
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B149 tag149 deg149 modelsChecked tagOK149, score149]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B150 : AdjMatrix 9 := paddedMatrix 9 104095664198492401140254
private def tag150 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36076, [0, 6, 5, 4, 1, 2, 3]), (36070, [0, 7, 4, 5, 1, 2, 3]), (36070, [0, 8, 4, 5, 1, 2, 3]), (36344, [0, 7, 6, 1, 2, 4, 3]), (36344, [0, 8, 6, 1, 2, 4, 3]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad150 : checkPaddedMatrix 9 5952979019 104095664198492401140254 = true := by decide +kernel
private theorem tagOK150 : checkTags B150 models tag150 = true := by decide +kernel
private theorem deg150 : degree B150 0 = 4 := by decide +kernel
private theorem score150 : evalTaggedGroups groups B150 tag150 = -4734788189487038663876352 := by decide +kernel

theorem checked150 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 150))) < 0 := by
  change evalPreparedRows rows (matrix 9 5952979019) < 0
  have eq : B150 = matrix 9 5952979019 := paddedMatrix_eq pad150
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B150 tag150 deg150 modelsChecked tagOK150, score150]
  decide +kernel

private def B151 : AdjMatrix 9 := paddedMatrix 9 104132338771701426274846
private def tag151 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 1, 3, 4, 2]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36070, [0, 6, 1, 5, 3, 4, 2]), (36070, [0, 7, 1, 5, 3, 4, 2]), (36070, [0, 8, 1, 5, 2, 4, 3]), (473163, [0, 1, 3, 4, 2, 6, 7]), (481355, [0, 1, 4, 2, 3, 6, 8]), (481355, [0, 1, 4, 2, 3, 7, 8])]
  | _ => []

private theorem pad151 : checkPaddedMatrix 9 5960960075 104132338771701426274846 = true := by decide +kernel
private theorem tagOK151 : checkTags B151 models tag151 = true := by decide +kernel
private theorem deg151 : degree B151 0 = 4 := by decide +kernel
private theorem score151 : evalTaggedGroups groups B151 tag151 = -3702860996584780916816256 := by decide +kernel

theorem checked151 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 151))) < 0 := by
  change evalPreparedRows rows (matrix 9 5960960075) < 0
  have eq : B151 = matrix 9 5960960075 := paddedMatrix_eq pad151
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B151 tag151 deg151 modelsChecked tagOK151, score151]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B152 : AdjMatrix 9 := paddedMatrix 9 104150425293767112557086
private def tag152 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(33965, [0, 2, 6, 1, 5, 3, 4]), (36070, [0, 7, 2, 5, 3, 4, 1]), (36070, [0, 8, 2, 5, 1, 4, 3]), (101752, [0, 7, 6, 2, 1, 3, 4]), (36344, [0, 8, 6, 1, 2, 4, 3]), (481355, [0, 2, 4, 1, 3, 7, 8])]
  | _ => []

private theorem pad152 : checkPaddedMatrix 9 5964501067 104150425293767112557086 = true := by decide +kernel
private theorem tagOK152 : checkTags B152 models tag152 = true := by decide +kernel
private theorem deg152 : degree B152 0 = 4 := by decide +kernel
private theorem score152 : evalTaggedGroups groups B152 tag152 = -3811921663919017093925184 := by decide +kernel

theorem checked152 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 152))) < 0 := by
  change evalPreparedRows rows (matrix 9 5964501067) < 0
  have eq : B152 = matrix 9 5964501067 := paddedMatrix_eq pad152
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B152 tag152 deg152 modelsChecked tagOK152, score152]
  decide +kernel

private def B153 : AdjMatrix 9 := paddedMatrix 9 104150425718178592490014
private def tag153 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36066, [0, 6, 4, 5, 1, 2, 3]), (36070, [0, 7, 4, 5, 2, 3, 1]), (36070, [0, 8, 4, 5, 1, 2, 3]), (101752, [0, 7, 6, 2, 1, 3, 4]), (36344, [0, 8, 6, 1, 2, 4, 3]), (481355, [0, 2, 4, 1, 3, 7, 8])]
  | _ => []

private theorem pad153 : checkPaddedMatrix 9 5964513355 104150425718178592490014 = true := by decide +kernel
private theorem tagOK153 : checkTags B153 models tag153 = true := by decide +kernel
private theorem deg153 : degree B153 0 = 4 := by decide +kernel
private theorem score153 : evalTaggedGroups groups B153 tag153 = -3638756212455468928142880 := by decide +kernel

theorem checked153 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 153))) < 0 := by
  change evalPreparedRows rows (matrix 9 5964513355) < 0
  have eq : B153 = matrix 9 5964513355 := paddedMatrix_eq pad153
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B153 tag153 deg153 modelsChecked tagOK153, score153]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B154 : AdjMatrix 9 := paddedMatrix 9 104151004430730709598750
private def tag154 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36076, [0, 6, 5, 4, 1, 2, 3]), (36070, [0, 7, 4, 5, 2, 3, 1]), (36070, [0, 8, 4, 5, 1, 2, 3]), (101752, [0, 7, 6, 2, 1, 3, 4]), (36344, [0, 8, 6, 1, 2, 4, 3]), (481355, [0, 2, 4, 1, 3, 7, 8])]
  | _ => []

private theorem pad154 : checkPaddedMatrix 9 5965561931 104151004430730709598750 = true := by decide +kernel
private theorem tagOK154 : checkTags B154 models tag154 = true := by decide +kernel
private theorem deg154 : degree B154 0 = 4 := by decide +kernel
private theorem score154 : evalTaggedGroups groups B154 tag154 = -738949739745554973085104 := by decide +kernel

theorem checked154 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 154))) < 0 := by
  change evalPreparedRows rows (matrix 9 5965561931) < 0
  have eq : B154 = matrix 9 5965561931 := paddedMatrix_eq pad154
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B154 tag154 deg154 modelsChecked tagOK154, score154]
  decide +kernel

private def B155 : AdjMatrix 9 := paddedMatrix 9 104445577632177340203550
private def tag155 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (101612, [0, 7, 5, 1, 2, 3, 4]), (36070, [0, 8, 1, 5, 2, 4, 3]), (101752, [0, 7, 6, 2, 1, 3, 4]), (36344, [0, 8, 6, 1, 2, 4, 3]), (481355, [0, 2, 4, 1, 3, 7, 8])]
  | _ => []

private theorem pad155 : checkPaddedMatrix 9 6031607883 104445577632177340203550 = true := by decide +kernel
private theorem tagOK155 : checkTags B155 models tag155 = true := by decide +kernel
private theorem deg155 : degree B155 0 = 4 := by decide +kernel
private theorem score155 : evalTaggedGroups groups B155 tag155 = -10431291886589030122518768 := by decide +kernel

theorem checked155 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 155))) < 0 := by
  change evalPreparedRows rows (matrix 9 6031607883) < 0
  have eq : B155 = matrix 9 6031607883 := paddedMatrix_eq pad155
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B155 tag155 deg155 modelsChecked tagOK155, score155]
  decide +kernel

end DegreeFourStarNinetyOne
