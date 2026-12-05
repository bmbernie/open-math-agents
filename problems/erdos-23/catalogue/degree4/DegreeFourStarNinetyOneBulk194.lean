import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B388 : AdjMatrix 9 := paddedMatrix 9 218172394428794118013470
private def tag388 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 4, 6, 3, 5, 1, 2]), (36076, [0, 7, 5, 4, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101752, [0, 8, 6, 3, 4, 1, 2]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad388 : checkPaddedMatrix 9 12562743371 218172394428794118013470 = true := by decide +kernel
private theorem tagOK388 : checkTags B388 models tag388 = true := by decide +kernel
private theorem deg388 : degree B388 0 = 4 := by decide +kernel
private theorem score388 : evalTaggedGroups groups B388 tag388 = -9325530361204659933492024 := by decide +kernel

theorem checked388 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 388))) < 0 := by
  change evalPreparedRows rows (matrix 9 12562743371) < 0
  have eq : B388 = matrix 9 12562743371 := paddedMatrix_eq pad388
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B388 tag388 deg388 modelsChecked tagOK388, score388]
  decide +kernel

private def B389 : AdjMatrix 9 := paddedMatrix 9 218227338339858581455390
private def tag389 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (36076, [0, 7, 5, 4, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36076, [0, 7, 6, 1, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad389 : checkPaddedMatrix 9 12574605387 218227338339858581455390 = true := by decide +kernel
private theorem tagOK389 : checkTags B389 models tag389 = true := by decide +kernel
private theorem deg389 : degree B389 0 = 4 := by decide +kernel
private theorem score389 : evalTaggedGroups groups B389 tag389 = -336858257463872582672064 := by decide +kernel

theorem checked389 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 389))) < 0 := by
  change evalPreparedRows rows (matrix 9 12574605387) < 0
  have eq : B389 = matrix 9 12574605387 := paddedMatrix_eq pad389
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B389 tag389 deg389 modelsChecked tagOK389, score389]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B390 : AdjMatrix 9 := paddedMatrix 9 246080590613450405986846
private def tag390 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36076, [0, 8, 5, 1, 2, 4, 3]), (34227, [0, 3, 4, 6, 7, 1, 2]), (36216, [0, 6, 8, 4, 2, 3, 1]), (36216, [0, 7, 8, 4, 2, 3, 1])]
  | _ => []

private theorem pad390 : checkPaddedMatrix 9 14077921355 246080590613450405986846 = true := by decide +kernel
private theorem tagOK390 : checkTags B390 models tag390 = true := by decide +kernel
private theorem deg390 : degree B390 0 = 4 := by decide +kernel
private theorem score390 : evalTaggedGroups groups B390 tag390 = -336857863498372477334880 := by decide +kernel

theorem checked390 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 390))) < 0 := by
  change evalPreparedRows rows (matrix 9 14077921355) < 0
  have eq : B390 = matrix 9 14077921355 := paddedMatrix_eq pad390
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B390 tag390 deg390 modelsChecked tagOK390, score390]
  decide +kernel

private def B391 : AdjMatrix 9 := paddedMatrix 9 246266636768162772943390
private def tag391 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33965, [0, 3, 7, 2, 5, 1, 4]), (36076, [0, 8, 5, 3, 2, 4, 1]), (36076, [0, 7, 6, 4, 2, 3, 1]), (33965, [0, 4, 8, 2, 6, 1, 3]), (36216, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad391 : checkPaddedMatrix 9 14118559819 246266636768162772943390 = true := by decide +kernel
private theorem tagOK391 : checkTags B391 models tag391 = true := by decide +kernel
private theorem deg391 : degree B391 0 = 4 := by decide +kernel
private theorem score391 : evalTaggedGroups groups B391 tag391 = -336852309048784445097504 := by decide +kernel

theorem checked391 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 391))) < 0 := by
  change evalPreparedRows rows (matrix 9 14118559819) < 0
  have eq : B391 = matrix 9 14118559819 := paddedMatrix_eq pad391
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B391 tag391 deg391 modelsChecked tagOK391, score391]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B392 : AdjMatrix 9 := paddedMatrix 9 246267215480714890052126
private def tag392 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 4, 1, 3])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33965, [0, 3, 7, 2, 5, 1, 4]), (36076, [0, 8, 5, 3, 2, 4, 1]), (36076, [0, 7, 6, 4, 2, 3, 1]), (33965, [0, 4, 8, 2, 6, 1, 3]), (36216, [0, 8, 7, 2, 3, 4, 1])]
  | _ => []

private theorem pad392 : checkPaddedMatrix 9 14119608395 246267215480714890052126 = true := by decide +kernel
private theorem tagOK392 : checkTags B392 models tag392 = true := by decide +kernel
private theorem deg392 : degree B392 0 = 4 := by decide +kernel
private theorem score392 : evalTaggedGroups groups B392 tag392 = -336854639569567895383968 := by decide +kernel

theorem checked392 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 392))) < 0 := by
  change evalPreparedRows rows (matrix 9 14119608395) < 0
  have eq : B392 = matrix 9 14119608395 := paddedMatrix_eq pad392
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B392 tag392 deg392 modelsChecked tagOK392, score392]
  decide +kernel

private def B393 : AdjMatrix 9 := paddedMatrix 9 255505974070077460808222
private def tag393 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 2, 4]), (101612, [0, 7, 5, 3, 1, 2, 4]), (101612, [0, 8, 5, 3, 1, 2, 4]), (36344, [0, 7, 6, 1, 2, 4, 3]), (36344, [0, 8, 6, 1, 2, 4, 3]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad393 : checkPaddedMatrix 9 14608965707 255505974070077460808222 = true := by decide +kernel
private theorem tagOK393 : checkTags B393 models tag393 = true := by decide +kernel
private theorem deg393 : degree B393 0 = 4 := by decide +kernel
private theorem score393 : evalTaggedGroups groups B393 tag393 = -336848463962653082688288 := by decide +kernel

theorem checked393 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 393))) < 0 := by
  change evalPreparedRows rows (matrix 9 14608965707) < 0
  have eq : B393 = matrix 9 14608965707 := paddedMatrix_eq pad393
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B393 tag393 deg393 modelsChecked tagOK393, score393]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B394 : AdjMatrix 9 := paddedMatrix 9 255506552782629577916958
private def tag394 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 2, 4]), (101612, [0, 7, 5, 3, 1, 2, 4]), (101612, [0, 8, 5, 3, 1, 2, 4]), (36344, [0, 7, 6, 1, 2, 4, 3]), (36344, [0, 8, 6, 1, 2, 4, 3]), (473163, [0, 1, 2, 4, 3, 7, 8])]
  | _ => []

private theorem pad394 : checkPaddedMatrix 9 14610014283 255506552782629577916958 = true := by decide +kernel
private theorem tagOK394 : checkTags B394 models tag394 = true := by decide +kernel
private theorem deg394 : degree B394 0 = 4 := by decide +kernel
private theorem score394 : evalTaggedGroups groups B394 tag394 = -2288047936594143070867968 := by decide +kernel

theorem checked394 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 394))) < 0 := by
  change evalPreparedRows rows (matrix 9 14610014283) < 0
  have eq : B394 = matrix 9 14610014283 := paddedMatrix_eq pad394
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B394 tag394 deg394 modelsChecked tagOK394, score394]
  decide +kernel

private def B395 : AdjMatrix 9 := paddedMatrix 9 255729816477975773119006
private def tag395 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1246, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 4, 3])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36070, [0, 7, 3, 5, 1, 2, 4]), (101612, [0, 8, 5, 3, 1, 2, 4]), (101612, [0, 7, 6, 4, 1, 2, 3]), (36070, [0, 8, 4, 6, 1, 2, 3]), (481355, [0, 1, 2, 3, 4, 8, 7])]
  | _ => []

private theorem pad395 : checkPaddedMatrix 9 14659625035 255729816477975773119006 = true := by decide +kernel
private theorem tagOK395 : checkTags B395 models tag395 = true := by decide +kernel
private theorem deg395 : degree B395 0 = 4 := by decide +kernel
private theorem score395 : evalTaggedGroups groups B395 tag395 = -4984482469340067313397184 := by decide +kernel

theorem checked395 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 395))) < 0 := by
  change evalPreparedRows rows (matrix 9 14659625035) < 0
  have eq : B395 = matrix 9 14659625035 := paddedMatrix_eq pad395
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B395 tag395 deg395 modelsChecked tagOK395, score395]
  decide +kernel

end DegreeFourStarNinetyOne
