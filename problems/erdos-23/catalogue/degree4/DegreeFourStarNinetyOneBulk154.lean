import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B308 : AdjMatrix 9 := paddedMatrix 9 179523758642903002808862
private def tag308 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 5, 6, 2, 4]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad308 : checkPaddedMatrix 9 10217398347 179523758642903002808862 = true := by decide +kernel
private theorem tagOK308 : checkTags B308 models tag308 = true := by decide +kernel
private theorem deg308 : degree B308 0 = 4 := by decide +kernel
private theorem score308 : evalTaggedGroups groups B308 tag308 = -336858655411307865594240 := by decide +kernel

theorem checked308 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 308))) < 0 := by
  change evalPreparedRows rows (matrix 9 10217398347) < 0
  have eq : B308 = matrix 9 10217398347 := paddedMatrix_eq pad308
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B308 tag308 deg308 modelsChecked tagOK308, score308]
  decide +kernel

private def B309 : AdjMatrix 9 := paddedMatrix 9 179523758926572707807774
private def tag309 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad309 : checkPaddedMatrix 9 10217406539 179523758926572707807774 = true := by decide +kernel
private theorem tagOK309 : checkTags B309 models tag309 = true := by decide +kernel
private theorem deg309 : degree B309 0 = 4 := by decide +kernel
private theorem score309 : evalTaggedGroups groups B309 tag309 = -336854980902932025953904 := by decide +kernel

theorem checked309 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 309))) < 0 := by
  change evalPreparedRows rows (matrix 9 10217406539) < 0
  have eq : B309 = matrix 9 10217406539 := paddedMatrix_eq pad309
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B309 tag309 deg309 modelsChecked tagOK309, score309]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B310 : AdjMatrix 9 := paddedMatrix 9 179523866729302649602590
private def tag310 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad310 : checkPaddedMatrix 9 10217594955 179523866729302649602590 = true := by decide +kernel
private theorem tagOK310 : checkTags B310 models tag310 = true := by decide +kernel
private theorem deg310 : degree B310 0 = 4 := by decide +kernel
private theorem score310 : evalTaggedGroups groups B310 tag310 = -336859642233542535565824 := by decide +kernel

theorem checked310 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 310))) < 0 := by
  change evalPreparedRows rows (matrix 9 10217594955) < 0
  have eq : B310 = matrix 9 10217594955 := paddedMatrix_eq pad310
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B310 tag310 deg310 modelsChecked tagOK310, score310]
  decide +kernel

private def B311 : AdjMatrix 9 := paddedMatrix 9 179524010848880182034974
private def tag311 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad311 : checkPaddedMatrix 9 10217857099 179524010848880182034974 = true := by decide +kernel
private theorem tagOK311 : checkTags B311 models tag311 = true := by decide +kernel
private theorem deg311 : degree B311 0 = 4 := by decide +kernel
private theorem score311 : evalTaggedGroups groups B311 tag311 = -336858982568791714220688 := by decide +kernel

theorem checked311 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 311))) < 0 := by
  change evalPreparedRows rows (matrix 9 10217857099) < 0
  have eq : B311 = matrix 9 10217857099 := paddedMatrix_eq pad311
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B311 tag311 deg311 modelsChecked tagOK311, score311]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B312 : AdjMatrix 9 := paddedMatrix 9 179524337355455119917598
private def tag312 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 3, 2, 4]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad312 : checkPaddedMatrix 9 10218446923 179524337355455119917598 = true := by decide +kernel
private theorem tagOK312 : checkTags B312 models tag312 = true := by decide +kernel
private theorem deg312 : degree B312 0 = 4 := by decide +kernel
private theorem score312 : evalTaggedGroups groups B312 tag312 = -336851035525527943948416 := by decide +kernel

theorem checked312 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 312))) < 0 := by
  change evalPreparedRows rows (matrix 9 10218446923) < 0
  have eq : B312 = matrix 9 10218446923 := paddedMatrix_eq pad312
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B312 tag312 deg312 modelsChecked tagOK312, score312]
  decide +kernel

private def B313 : AdjMatrix 9 := paddedMatrix 9 179524337639124824916510
private def tag313 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad313 : checkPaddedMatrix 9 10218455115 179524337639124824916510 = true := by decide +kernel
private theorem tagOK313 : checkTags B313 models tag313 = true := by decide +kernel
private theorem deg313 : degree B313 0 = 4 := by decide +kernel
private theorem score313 : evalTaggedGroups groups B313 tag313 = -3047619106303046577177120 := by decide +kernel

theorem checked313 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 313))) < 0 := by
  change evalPreparedRows rows (matrix 9 10218455115) < 0
  have eq : B313 = matrix 9 10218455115 := paddedMatrix_eq pad313
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B313 tag313 deg313 modelsChecked tagOK313, score313]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B314 : AdjMatrix 9 := paddedMatrix 9 179524589561432299143710
private def tag314 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 3, 7, 1, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33877, [0, 3, 5, 7, 1, 2, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad314 : checkPaddedMatrix 9 10218905675 179524589561432299143710 = true := by decide +kernel
private theorem tagOK314 : checkTags B314 models tag314 = true := by decide +kernel
private theorem deg314 : degree B314 0 = 4 := by decide +kernel
private theorem score314 : evalTaggedGroups groups B314 tag314 = -336855738380344821382752 := by decide +kernel

theorem checked314 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 314))) < 0 := by
  change evalPreparedRows rows (matrix 9 10218905675) < 0
  have eq : B314 = matrix 9 10218905675 := paddedMatrix_eq pad314
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B314 tag314 deg314 modelsChecked tagOK314, score314]
  decide +kernel

private def B315 : AdjMatrix 9 := paddedMatrix 9 179542313757046064218654
private def tag315 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36216, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad315 : checkPaddedMatrix 9 10221797451 179542313757046064218654 = true := by decide +kernel
private theorem tagOK315 : checkTags B315 models tag315 = true := by decide +kernel
private theorem deg315 : degree B315 0 = 4 := by decide +kernel
private theorem score315 : evalTaggedGroups groups B315 tag315 = -336858808082576494530528 := by decide +kernel

theorem checked315 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 315))) < 0 := by
  change evalPreparedRows rows (matrix 9 10221797451) < 0
  have eq : B315 = matrix 9 10221797451 := paddedMatrix_eq pad315
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B315 tag315 deg315 modelsChecked tagOK315, score315]
  decide +kernel

end DegreeFourStarNinetyOne
