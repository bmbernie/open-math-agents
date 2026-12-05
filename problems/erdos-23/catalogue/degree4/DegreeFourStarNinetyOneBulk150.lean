import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B300 : AdjMatrix 9 := paddedMatrix 9 142688164574388078182942
private def tag300 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (101612, [0, 7, 5, 4, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (101612, [0, 7, 6, 4, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad300 : checkPaddedMatrix 9 8284291147 142688164574388078182942 = true := by decide +kernel
private theorem tagOK300 : checkTags B300 models tag300 = true := by decide +kernel
private theorem deg300 : degree B300 0 = 4 := by decide +kernel
private theorem score300 : evalTaggedGroups groups B300 tag300 = -12591487046964307031364816 := by decide +kernel

theorem checked300 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 300))) < 0 := by
  change evalPreparedRows rows (matrix 9 8284291147) < 0
  have eq : B300 = matrix 9 8284291147 := paddedMatrix_eq pad300
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B300 tag300 deg300 modelsChecked tagOK300, score300]
  decide +kernel

private def B301 : AdjMatrix 9 := paddedMatrix 9 179468997123216811459102
private def tag301 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 3, 2, 4]), (33955, [0, 1, 3, 5, 7, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 1, 6, 7, 2, 3, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad301 : checkPaddedMatrix 9 10205864011 179468997123216811459102 = true := by decide +kernel
private theorem tagOK301 : checkTags B301 models tag301 = true := by decide +kernel
private theorem deg301 : degree B301 0 = 4 := by decide +kernel
private theorem score301 : evalTaggedGroups groups B301 tag301 = -336859460172963408803472 := by decide +kernel

theorem checked301 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 301))) < 0 := by
  change evalPreparedRows rows (matrix 9 10205864011) < 0
  have eq : B301 = matrix 9 10205864011 := paddedMatrix_eq pad301
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B301 tag301 deg301 modelsChecked tagOK301, score301]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B302 : AdjMatrix 9 := paddedMatrix 9 179469033152013847167518
private def tag302 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (33955, [0, 1, 3, 5, 7, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 1, 2, 6, 7, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad302 : checkPaddedMatrix 9 10205929547 179469033152013847167518 = true := by decide +kernel
private theorem tagOK302 : checkTags B302 models tag302 = true := by decide +kernel
private theorem deg302 : degree B302 0 = 4 := by decide +kernel
private theorem score302 : evalTaggedGroups groups B302 tag302 = -336854716348418141854896 := by decide +kernel

theorem checked302 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 302))) < 0 := by
  change evalPreparedRows rows (matrix 9 10205929547) < 0
  have eq : B302 = matrix 9 10205929547 := paddedMatrix_eq pad302
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B302 tag302 deg302 modelsChecked tagOK302, score302]
  decide +kernel

private def B303 : AdjMatrix 9 := paddedMatrix 9 179486865154738437390878
private def tag303 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 5, 6, 2, 4]), (33955, [0, 2, 3, 5, 7, 1, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 1, 2, 7, 6, 3, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (33965, [0, 2, 8, 1, 7, 3, 4])]
  | _ => []

private theorem pad303 : checkPaddedMatrix 9 10209009739 179486865154738437390878 = true := by decide +kernel
private theorem tagOK303 : checkTags B303 models tag303 = true := by decide +kernel
private theorem deg303 : degree B303 0 = 4 := by decide +kernel
private theorem score303 : evalTaggedGroups groups B303 tag303 = -336854099755392199048800 := by decide +kernel

theorem checked303 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 303))) < 0 := by
  change evalPreparedRows rows (matrix 9 10209009739) < 0
  have eq : B303 = matrix 9 10209009739 := paddedMatrix_eq pad303
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B303 tag303 deg303 modelsChecked tagOK303, score303]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B304 : AdjMatrix 9 := paddedMatrix 9 179486901183535473099294
private def tag304 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 5, 6, 1, 4]), (33955, [0, 2, 3, 5, 7, 1, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 2, 6, 7, 1, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 2, 8, 1, 7, 3, 4])]
  | _ => []

private theorem pad304 : checkPaddedMatrix 9 10209075275 179486901183535473099294 = true := by decide +kernel
private theorem tagOK304 : checkTags B304 models tag304 = true := by decide +kernel
private theorem deg304 : degree B304 0 = 4 := by decide +kernel
private theorem score304 : evalTaggedGroups groups B304 tag304 = -336848571500492221025184 := by decide +kernel

theorem checked304 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 304))) < 0 := by
  change evalPreparedRows rows (matrix 9 10209075275) < 0
  have eq : B304 = matrix 9 10209075275 := paddedMatrix_eq pad304
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B304 tag304 deg304 modelsChecked tagOK304, score304]
  decide +kernel

private def B305 : AdjMatrix 9 := paddedMatrix 9 179505420268881498800670
private def tag305 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 3, 6, 1, 2, 4]), (36066, [0, 8, 3, 6, 1, 2, 4]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad305 : checkPaddedMatrix 9 10213408843 179505420268881498800670 = true := by decide +kernel
private theorem tagOK305 : checkTags B305 models tag305 = true := by decide +kernel
private theorem deg305 : degree B305 0 = 4 := by decide +kernel
private theorem score305 : evalTaggedGroups groups B305 tag305 = -336859427825561690365824 := by decide +kernel

theorem checked305 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 305))) < 0 := by
  change evalPreparedRows rows (matrix 9 10213408843) < 0
  have eq : B305 = matrix 9 10213408843 := paddedMatrix_eq pad305
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B305 tag305 deg305 modelsChecked tagOK305, score305]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B306 : AdjMatrix 9 := paddedMatrix 9 179505564388459031233054
private def tag306 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad306 : checkPaddedMatrix 9 10213670987 179505564388459031233054 = true := by decide +kernel
private theorem tagOK306 : checkTags B306 models tag306 = true := by decide +kernel
private theorem deg306 : degree B306 0 = 4 := by decide +kernel
private theorem score306 : evalTaggedGroups groups B306 tag306 = -336857196434707183626288 := by decide +kernel

theorem checked306 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 306))) < 0 := by
  change evalPreparedRows rows (matrix 9 10213670987) < 0
  have eq : B306 = matrix 9 10213670987 := paddedMatrix_eq pad306
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B306 tag306 deg306 modelsChecked tagOK306, score306]
  decide +kernel

private def B307 : AdjMatrix 9 := paddedMatrix 9 179505998981433615909406
private def tag307 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 3, 6, 1, 2, 4]), (36066, [0, 8, 3, 6, 1, 2, 4]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad307 : checkPaddedMatrix 9 10214457419 179505998981433615909406 = true := by decide +kernel
private theorem tagOK307 : checkTags B307 models tag307 = true := by decide +kernel
private theorem deg307 : degree B307 0 = 4 := by decide +kernel
private theorem score307 : evalTaggedGroups groups B307 tag307 = -336855410220570816403440 := by decide +kernel

theorem checked307 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 307))) < 0 := by
  change evalPreparedRows rows (matrix 9 10214457419) < 0
  have eq : B307 = matrix 9 10214457419 := paddedMatrix_eq pad307
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B307 tag307 deg307 modelsChecked tagOK307, score307]
  decide +kernel

end DegreeFourStarNinetyOne
