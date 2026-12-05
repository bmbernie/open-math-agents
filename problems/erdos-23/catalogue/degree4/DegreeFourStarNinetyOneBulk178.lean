import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B356 : AdjMatrix 9 := paddedMatrix 9 217284894815619545268766
private def tag356 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (34227, [0, 1, 2, 6, 7, 3, 4]), (36344, [0, 8, 6, 1, 2, 3, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad356 : checkPaddedMatrix 9 12361875531 217284894815619545268766 = true := by decide +kernel
private theorem tagOK356 : checkTags B356 models tag356 = true := by decide +kernel
private theorem deg356 : degree B356 0 = 4 := by decide +kernel
private theorem score356 : evalTaggedGroups groups B356 tag356 = -8294052959752053085401312 := by decide +kernel

theorem checked356 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 356))) < 0 := by
  change evalPreparedRows rows (matrix 9 12361875531) < 0
  have eq : B356 = matrix 9 12361875531 := paddedMatrix_eq pad356
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B356 tag356 deg356 modelsChecked tagOK356, score356]
  decide +kernel

private def B357 : AdjMatrix 9 := paddedMatrix 9 217284966873222156354078
private def tag357 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 4, 1, 3, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36216, [0, 6, 7, 1, 2, 3, 4]), (36344, [0, 8, 6, 1, 3, 2, 4]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad357 : checkPaddedMatrix 9 12362006603 217284966873222156354078 = true := by decide +kernel
private theorem tagOK357 : checkTags B357 models tag357 = true := by decide +kernel
private theorem deg357 : degree B357 0 = 4 := by decide +kernel
private theorem score357 : evalTaggedGroups groups B357 tag357 = -2097774408464995459600224 := by decide +kernel

theorem checked357 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 357))) < 0 := by
  change evalPreparedRows rows (matrix 9 12362006603) < 0
  have eq : B357 = matrix 9 12362006603 := paddedMatrix_eq pad357
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B357 tag357 deg357 modelsChecked tagOK357, score357]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B358 : AdjMatrix 9 := paddedMatrix 9 217302726818361264964126
private def tag358 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 4, 5, 6, 1, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 2, 3, 7, 6, 1, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad358 : checkPaddedMatrix 9 12364955723 217302726818361264964126 = true := by decide +kernel
private theorem tagOK358 : checkTags B358 models tag358 = true := by decide +kernel
private theorem deg358 : degree B358 0 = 4 := by decide +kernel
private theorem score358 : evalTaggedGroups groups B358 tag358 = -22171146224909885730528624 := by decide +kernel

theorem checked358 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 358))) < 0 := by
  change evalPreparedRows rows (matrix 9 12364955723) < 0
  have eq : B358 = matrix 9 12364955723 := paddedMatrix_eq pad358
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B358 tag358 deg358 modelsChecked tagOK358, score358]
  decide +kernel

private def B359 : AdjMatrix 9 := paddedMatrix 9 217302798875963876049438
private def tag359 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33955, [0, 3, 4, 5, 7, 1, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36070, [0, 8, 3, 6, 1, 2, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad359 : checkPaddedMatrix 9 12365086795 217302798875963876049438 = true := by decide +kernel
private theorem tagOK359 : checkTags B359 models tag359 = true := by decide +kernel
private theorem deg359 : degree B359 0 = 4 := by decide +kernel
private theorem score359 : evalTaggedGroups groups B359 tag359 = -336852637673034870315360 := by decide +kernel

theorem checked359 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 359))) < 0 := by
  change evalPreparedRows rows (matrix 9 12365086795) < 0
  have eq : B359 = matrix 9 12365086795 := paddedMatrix_eq pad359
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B359 tag359 deg359 modelsChecked tagOK359, score359]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B360 : AdjMatrix 9 := paddedMatrix 9 217339584277711681913374
private def tag360 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (36066, [0, 7, 4, 5, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 1, 6, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad360 : checkPaddedMatrix 9 12373278795 217339584277711681913374 = true := by decide +kernel
private theorem tagOK360 : checkTags B360 models tag360 = true := by decide +kernel
private theorem deg360 : degree B360 0 = 4 := by decide +kernel
private theorem score360 : evalTaggedGroups groups B360 tag360 = -15813052781653381271059296 := by decide +kernel

theorem checked360 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 360))) < 0 := by
  change evalPreparedRows rows (matrix 9 12373278795) < 0
  have eq : B360 = matrix 9 12373278795 := paddedMatrix_eq pad360
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B360 tag360 deg360 modelsChecked tagOK360, score360]
  decide +kernel

private def B361 : AdjMatrix 9 := paddedMatrix 9 217339728392908347703838
private def tag361 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 4, 5, 1, 3, 2]), (36066, [0, 7, 4, 5, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36216, [0, 7, 6, 3, 1, 2, 4]), (36344, [0, 8, 6, 1, 3, 2, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad361 : checkPaddedMatrix 9 12373540939 217339728392908347703838 = true := by decide +kernel
private theorem tagOK361 : checkTags B361 models tag361 = true := by decide +kernel
private theorem deg361 : degree B361 0 = 4 := by decide +kernel
private theorem score361 : evalTaggedGroups groups B361 tag361 = -12823211012487738325321392 := by decide +kernel

theorem checked361 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 361))) < 0 := by
  change evalPreparedRows rows (matrix 9 12373540939) < 0
  have eq : B361 = matrix 9 12373540939 := paddedMatrix_eq pad361
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B361 tag361 deg361 modelsChecked tagOK361, score361]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B362 : AdjMatrix 9 := paddedMatrix 9 217339764421705383412254
private def tag362 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 4, 5, 2, 3, 1]), (36066, [0, 7, 4, 5, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (34227, [0, 2, 3, 6, 7, 1, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad362 : checkPaddedMatrix 9 12373606475 217339764421705383412254 = true := by decide +kernel
private theorem tagOK362 : checkTags B362 models tag362 = true := by decide +kernel
private theorem deg362 : degree B362 0 = 4 := by decide +kernel
private theorem score362 : evalTaggedGroups groups B362 tag362 = -13356811265052157897126752 := by decide +kernel

theorem checked362 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 362))) < 0 := by
  change evalPreparedRows rows (matrix 9 12373606475) < 0
  have eq : B362 = matrix 9 12373606475 := paddedMatrix_eq pad362
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B362 tag362 deg362 modelsChecked tagOK362, score362]
  decide +kernel

private def B363 : AdjMatrix 9 := paddedMatrix 9 217340162990263799022110
private def tag363 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (36066, [0, 7, 4, 5, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 1, 6, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad363 : checkPaddedMatrix 9 12374327371 217340162990263799022110 = true := by decide +kernel
private theorem tagOK363 : checkTags B363 models tag363 = true := by decide +kernel
private theorem deg363 : degree B363 0 = 4 := by decide +kernel
private theorem score363 : evalTaggedGroups groups B363 tag363 = -336855054732686893100880 := by decide +kernel

theorem checked363 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 363))) < 0 := by
  change evalPreparedRows rows (matrix 9 12374327371) < 0
  have eq : B363 = matrix 9 12374327371 := paddedMatrix_eq pad363
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B363 tag363 deg363 modelsChecked tagOK363, score363]
  decide +kernel

end DegreeFourStarNinetyOne
