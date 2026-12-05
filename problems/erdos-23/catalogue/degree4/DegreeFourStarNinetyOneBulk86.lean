import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B172 : AdjMatrix 9 := paddedMatrix 9 122984695178607087567390
private def tag172 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 3, 4]), (36344, [0, 7, 5, 1, 2, 4, 3]), (101752, [0, 8, 5, 1, 2, 3, 4]), (481355, [0, 1, 2, 3, 4, 7, 6]), (481355, [0, 1, 3, 2, 4, 8, 6]), (481355, [0, 1, 4, 2, 3, 8, 7])]
  | _ => []

private theorem pad172 : checkPaddedMatrix 9 7025924171 122984695178607087567390 = true := by decide +kernel
private theorem tagOK172 : checkTags B172 models tag172 = true := by decide +kernel
private theorem deg172 : degree B172 0 = 4 := by decide +kernel
private theorem score172 : evalTaggedGroups groups B172 tag172 = -4182737427052028176835232 := by decide +kernel

theorem checked172 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 172))) < 0 := by
  change evalPreparedRows rows (matrix 9 7025924171) < 0
  have eq : B172 = matrix 9 7025924171 := paddedMatrix_eq pad172
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B172 tag172 deg172 modelsChecked tagOK172, score172]
  decide +kernel

private def B173 : AdjMatrix 9 := paddedMatrix 9 122984839298184619999774
private def tag173 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 1, 2, 4, 3]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(36344, [0, 6, 5, 1, 2, 4, 3]), (36344, [0, 7, 5, 1, 2, 4, 3]), (101752, [0, 8, 5, 1, 2, 3, 4]), (473163, [0, 1, 2, 4, 3, 6, 7]), (481355, [0, 1, 4, 2, 3, 8, 6]), (481355, [0, 1, 4, 2, 3, 8, 7])]
  | _ => []

private theorem pad173 : checkPaddedMatrix 9 7026186315 122984839298184619999774 = true := by decide +kernel
private theorem tagOK173 : checkTags B173 models tag173 = true := by decide +kernel
private theorem deg173 : degree B173 0 = 4 := by decide +kernel
private theorem score173 : evalTaggedGroups groups B173 tag173 = -1454112179295132129797088 := by decide +kernel

theorem checked173 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 173))) < 0 := by
  change evalPreparedRows rows (matrix 9 7026186315) < 0
  have eq : B173 = matrix 9 7026186315 := paddedMatrix_eq pad173
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B173 tag173 deg173 modelsChecked tagOK173, score173]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B174 : AdjMatrix 9 := paddedMatrix 9 122984875821770444571166
private def tag174 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (36344, [0, 7, 5, 2, 4, 1, 3]), (101752, [0, 8, 5, 4, 2, 1, 3]), (101752, [0, 7, 6, 4, 3, 1, 2]), (36344, [0, 8, 6, 3, 4, 1, 2]), (481355, [0, 1, 4, 2, 3, 8, 7])]
  | _ => []

private theorem pad174 : checkPaddedMatrix 9 7026266187 122984875821770444571166 = true := by decide +kernel
private theorem tagOK174 : checkTags B174 models tag174 = true := by decide +kernel
private theorem deg174 : degree B174 0 = 4 := by decide +kernel
private theorem score174 : evalTaggedGroups groups B174 tag174 = -776169174901991740970112 := by decide +kernel

theorem checked174 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 174))) < 0 := by
  change evalPreparedRows rows (matrix 9 7026266187) < 0
  have eq : B174 = matrix 9 7026266187 := paddedMatrix_eq pad174
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B174 tag174 deg174 modelsChecked tagOK174, score174]
  decide +kernel

private def B175 : AdjMatrix 9 := paddedMatrix 9 122985525956398887158302
private def tag175 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(101612, [0, 6, 5, 1, 2, 3, 4]), (36070, [0, 7, 1, 5, 2, 4, 3]), (36070, [0, 8, 1, 5, 3, 4, 2]), (481355, [0, 2, 4, 1, 3, 6, 7]), (481355, [0, 3, 4, 1, 2, 6, 8]), (481355, [0, 1, 4, 2, 3, 8, 7])]
  | _ => []

private theorem pad175 : checkPaddedMatrix 9 7027427403 122985525956398887158302 = true := by decide +kernel
private theorem tagOK175 : checkTags B175 models tag175 = true := by decide +kernel
private theorem deg175 : degree B175 0 = 4 := by decide +kernel
private theorem score175 : evalTaggedGroups groups B175 tag175 = -4674307447762064563023072 := by decide +kernel

theorem checked175 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 175))) < 0 := by
  change evalPreparedRows rows (matrix 9 7027427403) < 0
  have eq : B175 = matrix 9 7027427403 := paddedMatrix_eq pad175
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B175 tag175 deg175 modelsChecked tagOK175, score175]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B176 : AdjMatrix 9 := paddedMatrix 9 123021697393074173837854
private def tag176 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 2, 4, 1, 3]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(36216, [0, 5, 6, 4, 2, 3, 1]), (36344, [0, 7, 5, 3, 4, 1, 2]), (36344, [0, 8, 5, 3, 4, 1, 2]), (101752, [0, 7, 6, 4, 2, 1, 3]), (101752, [0, 8, 6, 4, 2, 1, 3]), (473163, [0, 1, 3, 4, 2, 7, 8])]
  | _ => []

private theorem pad176 : checkPaddedMatrix 9 7034527819 123021697393074173837854 = true := by decide +kernel
private theorem tagOK176 : checkTags B176 models tag176 = true := by decide +kernel
private theorem deg176 : degree B176 0 = 4 := by decide +kernel
private theorem score176 : evalTaggedGroups groups B176 tag176 = -1694312347363006159564416 := by decide +kernel

theorem checked176 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 176))) < 0 := by
  change evalPreparedRows rows (matrix 9 7034527819) < 0
  have eq : B176 = matrix 9 7034527819 := paddedMatrix_eq pad176
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B176 tag176 deg176 modelsChecked tagOK176, score176]
  decide +kernel

private def B177 : AdjMatrix 9 := paddedMatrix 9 123021804703214299759134
private def tag177 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 1, 3, 4, 2]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(36070, [0, 6, 1, 5, 3, 4, 2]), (36070, [0, 7, 1, 5, 3, 4, 2]), (36070, [0, 8, 1, 5, 3, 4, 2]), (473163, [0, 1, 3, 4, 2, 6, 7]), (473163, [0, 1, 3, 4, 2, 6, 8]), (473163, [0, 1, 3, 4, 2, 7, 8])]
  | _ => []

private theorem pad177 : checkPaddedMatrix 9 7034701899 123021804703214299759134 = true := by decide +kernel
private theorem tagOK177 : checkTags B177 models tag177 = true := by decide +kernel
private theorem deg177 : degree B177 0 = 4 := by decide +kernel
private theorem score177 : evalTaggedGroups groups B177 tag177 = -1676115657214261499081088 := by decide +kernel

theorem checked177 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 177))) < 0 := by
  change evalPreparedRows rows (matrix 9 7034701899) < 0
  have eq : B177 = matrix 9 7034701899 := paddedMatrix_eq pad177
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B177 tag177 deg177 modelsChecked tagOK177, score177]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B178 : AdjMatrix 9 := paddedMatrix 9 123022419444563452576286
private def tag178 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(101612, [0, 6, 5, 1, 2, 3, 4]), (36070, [0, 7, 1, 5, 3, 4, 2]), (36070, [0, 8, 1, 5, 3, 4, 2]), (481355, [0, 3, 4, 1, 2, 6, 7]), (481355, [0, 3, 4, 1, 2, 6, 8]), (473163, [0, 1, 3, 4, 2, 7, 8])]
  | _ => []

private theorem pad178 : checkPaddedMatrix 9 7035816011 123022419444563452576286 = true := by decide +kernel
private theorem tagOK178 : checkTags B178 models tag178 = true := by decide +kernel
private theorem deg178 : degree B178 0 = 4 := by decide +kernel
private theorem score178 : evalTaggedGroups groups B178 tag178 = -336853322903508783893856 := by decide +kernel

theorem checked178 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 178))) < 0 := by
  change evalPreparedRows rows (matrix 9 7035816011) < 0
  have eq : B178 = matrix 9 7035816011 := paddedMatrix_eq pad178
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B178 tag178 deg178 modelsChecked tagOK178, score178]
  decide +kernel

private def B179 : AdjMatrix 9 := paddedMatrix 9 123040287616822575251998
private def tag179 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 2, 3, 4, 1]), (1246, [0, 8, 1, 3, 4, 2])]
  | 6 => [(101752, [0, 6, 5, 2, 1, 3, 4]), (101752, [0, 7, 5, 2, 1, 3, 4]), (101752, [0, 8, 5, 1, 2, 3, 4]), (473163, [0, 2, 3, 4, 1, 6, 7]), (481355, [0, 3, 4, 1, 2, 6, 8]), (481355, [0, 3, 4, 1, 2, 7, 8])]
  | _ => []

private theorem pad179 : checkPaddedMatrix 9 7038965835 123040287616822575251998 = true := by decide +kernel
private theorem tagOK179 : checkTags B179 models tag179 = true := by decide +kernel
private theorem deg179 : degree B179 0 = 4 := by decide +kernel
private theorem score179 : evalTaggedGroups groups B179 tag179 = -3738814772646403254956544 := by decide +kernel

theorem checked179 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 179))) < 0 := by
  change evalPreparedRows rows (matrix 9 7038965835) < 0
  have eq : B179 = matrix 9 7038965835 := paddedMatrix_eq pad179
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B179 tag179 deg179 modelsChecked tagOK179, score179]
  decide +kernel

end DegreeFourStarNinetyOne
