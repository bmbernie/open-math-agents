import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B364 : AdjMatrix 9 := paddedMatrix 9 217394924518711690232350
private def tag364 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 1, 7, 4, 6, 2, 3]), (36070, [0, 8, 1, 6, 2, 3, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad364 : checkPaddedMatrix 9 12385861707 217394924518711690232350 = true := by decide +kernel
private theorem tagOK364 : checkTags B364 models tag364 = true := by decide +kernel
private theorem deg364 : degree B364 0 = 4 := by decide +kernel
private theorem score364 : evalTaggedGroups groups B364 tag364 = -336845522994271991312832 := by decide +kernel

theorem checked364 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 364))) < 0 := by
  change evalPreparedRows rows (matrix 9 12385861707) < 0
  have eq : B364 = matrix 9 12385861707 := paddedMatrix_eq pad364
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B364 tag364 deg364 modelsChecked tagOK364, score364]
  decide +kernel

private def B365 : AdjMatrix 9 := paddedMatrix 9 217395503231263807341086
private def tag365 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 1, 7, 4, 6, 2, 3]), (36070, [0, 8, 1, 6, 2, 3, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad365 : checkPaddedMatrix 9 12386910283 217395503231263807341086 = true := by decide +kernel
private theorem tagOK365 : checkTags B365 models tag365 = true := by decide +kernel
private theorem deg365 : degree B365 0 = 4 := by decide +kernel
private theorem score365 : evalTaggedGroups groups B365 tag365 = -9029899398230902609831872 := by decide +kernel

theorem checked365 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 365))) < 0 := by
  change evalPreparedRows rows (matrix 9 12386910283) < 0
  have eq : B365 = matrix 9 12386910283 := paddedMatrix_eq pad365
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B365 tag365 deg365 modelsChecked tagOK365, score365]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B366 : AdjMatrix 9 := paddedMatrix 9 217413371262785433272862
private def tag366 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (33965, [0, 4, 7, 2, 5, 1, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 1, 6, 2, 4, 3]), (36070, [0, 8, 1, 6, 2, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad366 : checkPaddedMatrix 9 12390056011 217413371262785433272862 = true := by decide +kernel
private theorem tagOK366 : checkTags B366 models tag366 = true := by decide +kernel
private theorem deg366 : degree B366 0 = 4 := by decide +kernel
private theorem score366 : evalTaggedGroups groups B366 tag366 = -336852957354309566685504 := by decide +kernel

theorem checked366 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 366))) < 0 := by
  change evalPreparedRows rows (matrix 9 12390056011) < 0
  have eq : B366 = matrix 9 12390056011 := paddedMatrix_eq pad366
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B366 tag366 deg366 modelsChecked tagOK366, score366]
  decide +kernel

private def B367 : AdjMatrix 9 := paddedMatrix 9 217413949975337550381598
private def tag367 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (33965, [0, 4, 7, 2, 5, 1, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 1, 6, 2, 4, 3]), (36070, [0, 8, 1, 6, 2, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad367 : checkPaddedMatrix 9 12391104587 217413949975337550381598 = true := by decide +kernel
private theorem tagOK367 : checkTags B367 models tag367 = true := by decide +kernel
private theorem deg367 : degree B367 0 = 4 := by decide +kernel
private theorem score367 : evalTaggedGroups groups B367 tag367 = -15342819291008421964542864 := by decide +kernel

theorem checked367 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 367))) < 0 := by
  change evalPreparedRows rows (matrix 9 12391104587) < 0
  have eq : B367 = matrix 9 12391104587 := paddedMatrix_eq pad367
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B367 tag367 deg367 modelsChecked tagOK367, score367]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B368 : AdjMatrix 9 := paddedMatrix 9 217450589014521232622110
private def tag368 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 4, 6, 2, 5, 1, 3]), (33965, [0, 4, 7, 3, 5, 1, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101752, [0, 8, 6, 2, 4, 1, 3]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad368 : checkPaddedMatrix 9 12399034443 217450589014521232622110 = true := by decide +kernel
private theorem tagOK368 : checkTags B368 models tag368 = true := by decide +kernel
private theorem deg368 : degree B368 0 = 4 := by decide +kernel
private theorem score368 : evalTaggedGroups groups B368 tag368 = -4597249247344694352799872 := by decide +kernel

theorem checked368 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 368))) < 0 := by
  change evalPreparedRows rows (matrix 9 12399034443) < 0
  have eq : B368 = matrix 9 12399034443 := paddedMatrix_eq pad368
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B368 tag368 deg368 modelsChecked tagOK368, score368]
  decide +kernel

private def B369 : AdjMatrix 9 := paddedMatrix 9 217450661072123843707422
private def tag369 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 4, 6, 3, 5, 1, 2]), (33965, [0, 4, 7, 3, 5, 1, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101752, [0, 8, 6, 3, 4, 1, 2]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad369 : checkPaddedMatrix 9 12399165515 217450661072123843707422 = true := by decide +kernel
private theorem tagOK369 : checkTags B369 models tag369 = true := by decide +kernel
private theorem deg369 : degree B369 0 = 4 := by decide +kernel
private theorem score369 : evalTaggedGroups groups B369 tag369 = -7683339915027000129882528 := by decide +kernel

theorem checked369 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 369))) < 0 := by
  change evalPreparedRows rows (matrix 9 12399165515) < 0
  have eq : B369 = matrix 9 12399165515 := paddedMatrix_eq pad369
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B369 tag369 deg369 modelsChecked tagOK369, score369]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B370 : AdjMatrix 9 := paddedMatrix 9 217468819581423355101726
private def tag370 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36070, [0, 7, 4, 5, 1, 3, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36070, [0, 7, 3, 6, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (481355, [0, 1, 3, 2, 4, 7, 8])]
  | _ => []

private theorem pad370 : checkPaddedMatrix 9 12402835531 217468819581423355101726 = true := by decide +kernel
private theorem tagOK370 : checkTags B370 models tag370 = true := by decide +kernel
private theorem deg370 : degree B370 0 = 4 := by decide +kernel
private theorem score370 : evalTaggedGroups groups B370 tag370 = -3138522342622193633426496 := by decide +kernel

theorem checked370 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 370))) < 0 := by
  change evalPreparedRows rows (matrix 9 12402835531) < 0
  have eq : B370 = matrix 9 12402835531 := paddedMatrix_eq pad370
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B370 tag370 deg370 modelsChecked tagOK370, score370]
  decide +kernel

private def B371 : AdjMatrix 9 := paddedMatrix 9 217469398293975472210462
private def tag371 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1246, [0, 7, 1, 3, 4, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36070, [0, 7, 4, 5, 1, 3, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36070, [0, 7, 3, 6, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (481355, [0, 1, 3, 2, 4, 7, 8])]
  | _ => []

private theorem pad371 : checkPaddedMatrix 9 12403884107 217469398293975472210462 = true := by decide +kernel
private theorem tagOK371 : checkTags B371 models tag371 = true := by decide +kernel
private theorem deg371 : degree B371 0 = 4 := by decide +kernel
private theorem score371 : evalTaggedGroups groups B371 tag371 = -5995689274871567622660096 := by decide +kernel

theorem checked371 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 371))) < 0 := by
  change evalPreparedRows rows (matrix 9 12403884107) < 0
  have eq : B371 = matrix 9 12403884107 := paddedMatrix_eq pad371
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B371 tag371 deg371 modelsChecked tagOK371, score371]
  decide +kernel

end DegreeFourStarNinetyOne
