import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B324 : AdjMatrix 9 := paddedMatrix 9 179782632304866570404382
private def tag324 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (34028, [0, 5, 7, 2, 3, 1, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 2, 6, 7, 1, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 2, 8, 1, 7, 3, 4])]
  | _ => []

private theorem pad324 : checkPaddedMatrix 9 10277232715 179782632304866570404382 = true := by decide +kernel
private theorem tagOK324 : checkTags B324 models tag324 = true := by decide +kernel
private theorem deg324 : degree B324 0 = 4 := by decide +kernel
private theorem score324 : evalTaggedGroups groups B324 tag324 = -336868685698173181620480 := by decide +kernel

theorem checked324 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 324))) < 0 := by
  change evalPreparedRows rows (matrix 9 10277232715) < 0
  have eq : B324 = matrix 9 10277232715 := paddedMatrix_eq pad324
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B324 tag324 deg324 modelsChecked tagOK324, score324]
  decide +kernel

private def B325 : AdjMatrix 9 := paddedMatrix 9 179818911335351688004126
private def tag325 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad325 : checkPaddedMatrix 9 10284515403 179818911335351688004126 = true := by decide +kernel
private theorem tagOK325 : checkTags B325 models tag325 = true := by decide +kernel
private theorem deg325 : degree B325 0 = 4 := by decide +kernel
private theorem score325 : evalTaggedGroups groups B325 tag325 = -336865582388378124628128 := by decide +kernel

theorem checked325 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 325))) < 0 := by
  change evalPreparedRows rows (matrix 9 10284515403) < 0
  have eq : B325 = matrix 9 10284515403 := paddedMatrix_eq pad325
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B325 tag325 deg325 modelsChecked tagOK325, score325]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B326 : AdjMatrix 9 := paddedMatrix 9 179819490047903805112862
private def tag326 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad326 : checkPaddedMatrix 9 10285563979 179819490047903805112862 = true := by decide +kernel
private theorem tagOK326 : checkTags B326 models tag326 = true := by decide +kernel
private theorem deg326 : degree B326 0 = 4 := by decide +kernel
private theorem score326 : evalTaggedGroups groups B326 tag326 = -336855497000921740661040 := by decide +kernel

theorem checked326 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 326))) < 0 := by
  change evalPreparedRows rows (matrix 9 10285563979) < 0
  have eq : B326 = matrix 9 10285563979 := paddedMatrix_eq pad326
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B326 tag326 deg326 modelsChecked tagOK326, score326]
  decide +kernel

private def B327 : AdjMatrix 9 := paddedMatrix 9 179893528955285030699550
private def tag327 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (34028, [0, 7, 5, 3, 4, 1, 2]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad327 : checkPaddedMatrix 9 10302791755 179893528955285030699550 = true := by decide +kernel
private theorem tagOK327 : checkTags B327 models tag327 = true := by decide +kernel
private theorem deg327 : degree B327 0 = 4 := by decide +kernel
private theorem score327 : evalTaggedGroups groups B327 tag327 = -336856644895713460939152 := by decide +kernel

theorem checked327 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 327))) < 0 := by
  change evalPreparedRows rows (matrix 9 10302791755) < 0
  have eq : B327 = matrix 9 10302791755 := paddedMatrix_eq pad327
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B327 tag327 deg327 modelsChecked tagOK327, score327]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B328 : AdjMatrix 9 := paddedMatrix 9 180061634805381766513182
private def tag328 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (33955, [0, 1, 3, 5, 7, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (34028, [0, 6, 7, 1, 2, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad328 : checkPaddedMatrix 9 10340147275 180061634805381766513182 = true := by decide +kernel
private theorem tagOK328 : checkTags B328 models tag328 = true := by decide +kernel
private theorem deg328 : degree B328 0 = 4 := by decide +kernel
private theorem score328 : evalTaggedGroups groups B328 tag328 = -336858877544619795230304 := by decide +kernel

theorem checked328 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 328))) < 0 := by
  change evalPreparedRows rows (matrix 9 10340147275) < 0
  have eq : B328 = matrix 9 10340147275 := paddedMatrix_eq pad328
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B328 tag328 deg328 modelsChecked tagOK328, score328]
  decide +kernel

private def B329 : AdjMatrix 9 := paddedMatrix 9 180079466808106356736542
private def tag329 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 5, 6, 2, 4]), (33955, [0, 2, 3, 5, 7, 1, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (34028, [0, 7, 6, 1, 2, 3, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (33965, [0, 2, 8, 1, 7, 3, 4])]
  | _ => []

private theorem pad329 : checkPaddedMatrix 9 10343227467 180079466808106356736542 = true := by decide +kernel
private theorem tagOK329 : checkTags B329 models tag329 = true := by decide +kernel
private theorem deg329 : degree B329 0 = 4 := by decide +kernel
private theorem score329 : evalTaggedGroups groups B329 tag329 = -336852237636909189853200 := by decide +kernel

theorem checked329 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 329))) < 0 := by
  change evalPreparedRows rows (matrix 9 10343227467) < 0
  have eq : B329 = matrix 9 10343227467 := paddedMatrix_eq pad329
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B329 tag329 deg329 modelsChecked tagOK329, score329]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B330 : AdjMatrix 9 := paddedMatrix 9 180116360296270922154526
private def tag330 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 5, 6, 2, 4]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (34028, [0, 7, 6, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad330 : checkPaddedMatrix 9 10351616075 180116360296270922154526 = true := by decide +kernel
private theorem tagOK330 : checkTags B330 models tag330 = true := by decide +kernel
private theorem deg330 : degree B330 0 = 4 := by decide +kernel
private theorem score330 : evalTaggedGroups groups B330 tag330 = -336855365265141880434576 := by decide +kernel

theorem checked330 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 330))) < 0 := by
  change evalPreparedRows rows (matrix 9 10351616075) < 0
  have eq : B330 = matrix 9 10351616075 := paddedMatrix_eq pad330
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B330 tag330 deg330 modelsChecked tagOK330, score330]
  decide +kernel

private def B331 : AdjMatrix 9 := paddedMatrix 9 180116360579940627153438
private def tag331 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 7, 6, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad331 : checkPaddedMatrix 9 10351624267 180116360579940627153438 = true := by decide +kernel
private theorem tagOK331 : checkTags B331 models tag331 = true := by decide +kernel
private theorem deg331 : degree B331 0 = 4 := by decide +kernel
private theorem score331 : evalTaggedGroups groups B331 tag331 = -3927321178427176868311056 := by decide +kernel

theorem checked331 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 331))) < 0 := by
  change evalPreparedRows rows (matrix 9 10351624267) < 0
  have eq : B331 = matrix 9 10351624267 := paddedMatrix_eq pad331
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B331 tag331 deg331 modelsChecked tagOK331, score331]
  decide +kernel

end DegreeFourStarNinetyOne
