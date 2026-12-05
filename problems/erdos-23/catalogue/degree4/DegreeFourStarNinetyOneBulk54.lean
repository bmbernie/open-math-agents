import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B108 : AdjMatrix 9 := paddedMatrix 9 66574448271192710644254
private def tag108 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 3, 5, 6, 1, 2, 4]), (36076, [0, 7, 5, 3, 1, 4, 2]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36070, [0, 8, 3, 6, 1, 2, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad108 : checkPaddedMatrix 9 3863224395 66574448271192710644254 = true := by decide +kernel
private theorem tagOK108 : checkTags B108 models tag108 = true := by decide +kernel
private theorem deg108 : degree B108 0 = 4 := by decide +kernel
private theorem score108 : evalTaggedGroups groups B108 tag108 = -3866909455665831536116704 := by decide +kernel

theorem checked108 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 108))) < 0 := by
  change evalPreparedRows rows (matrix 9 3863224395) < 0
  have eq : B108 = matrix 9 3863224395 := paddedMatrix_eq pad108
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B108 tag108 deg108 modelsChecked tagOK108, score108]
  decide +kernel

private def B109 : AdjMatrix 9 := paddedMatrix 9 66574954926142216667678
private def tag109 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (36076, [0, 7, 5, 3, 1, 4, 2]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 2, 6, 1, 4, 3]), (36070, [0, 8, 2, 6, 1, 3, 4]), (101752, [0, 8, 7, 1, 4, 2, 3])]
  | _ => []

private theorem pad109 : checkPaddedMatrix 9 3864141899 66574954926142216667678 = true := by decide +kernel
private theorem tagOK109 : checkTags B109 models tag109 = true := by decide +kernel
private theorem deg109 : degree B109 0 = 4 := by decide +kernel
private theorem score109 : evalTaggedGroups groups B109 tag109 = -4009666995752169342874320 := by decide +kernel

theorem checked109 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 109))) < 0 := by
  change evalPreparedRows rows (matrix 9 3864141899) < 0
  have eq : B109 = matrix 9 3864141899 := paddedMatrix_eq pad109
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B109 tag109 deg109 modelsChecked tagOK109, score109]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B110 : AdjMatrix 9 := paddedMatrix 9 66592822957663842599454
private def tag110 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 5, 6, 1, 4]), (36076, [0, 7, 5, 3, 2, 4, 1]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 4, 6, 1, 3]), (36070, [0, 8, 2, 6, 1, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad110 : checkPaddedMatrix 9 3867287627 66592822957663842599454 = true := by decide +kernel
private theorem tagOK110 : checkTags B110 models tag110 = true := by decide +kernel
private theorem deg110 : degree B110 0 = 4 := by decide +kernel
private theorem score110 : evalTaggedGroups groups B110 tag110 = -7246690497619985057471424 := by decide +kernel

theorem checked110 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 110))) < 0 := by
  change evalPreparedRows rows (matrix 9 3867287627) < 0
  have eq : B110 = matrix 9 3867287627 := paddedMatrix_eq pad110
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B110 tag110 deg110 modelsChecked tagOK110, score110]
  decide +kernel

private def B111 : AdjMatrix 9 := paddedMatrix 9 66593401670215959708190
private def tag111 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 2, 6, 1, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 3, 1, 4]), (36076, [0, 7, 5, 3, 2, 4, 1]), (36070, [0, 8, 3, 5, 1, 2, 4]), (33965, [0, 2, 7, 4, 6, 1, 3]), (36070, [0, 8, 2, 6, 1, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad111 : checkPaddedMatrix 9 3868336203 66593401670215959708190 = true := by decide +kernel
private theorem tagOK111 : checkTags B111 models tag111 = true := by decide +kernel
private theorem deg111 : degree B111 0 = 4 := by decide +kernel
private theorem score111 : evalTaggedGroups groups B111 tag111 = -336854558999204174785248 := by decide +kernel

theorem checked111 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 111))) < 0 := by
  change evalPreparedRows rows (matrix 9 3868336203) < 0
  have eq : B111 = matrix 9 3868336203 := paddedMatrix_eq pad111
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B111 tag111 deg111 modelsChecked tagOK111, score111]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B112 : AdjMatrix 9 := paddedMatrix 9 66611305730534571213342
private def tag112 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 3, 5, 1, 2, 4]), (101612, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36344, [0, 7, 6, 1, 2, 4, 3]), (36344, [0, 8, 6, 1, 2, 3, 4]), (481355, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad112 : checkPaddedMatrix 9 3871547467 66611305730534571213342 = true := by decide +kernel
private theorem tagOK112 : checkTags B112 models tag112 = true := by decide +kernel
private theorem deg112 : degree B112 0 = 4 := by decide +kernel
private theorem score112 : evalTaggedGroups groups B112 tag112 = -10476547489694890646188272 := by decide +kernel

theorem checked112 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 112))) < 0 := by
  change evalPreparedRows rows (matrix 9 3871547467) < 0
  have eq : B112 = matrix 9 3871547467 := paddedMatrix_eq pad112
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B112 tag112 deg112 modelsChecked tagOK112, score112]
  decide +kernel

private def B113 : AdjMatrix 9 := paddedMatrix 9 66611884443086688322078
private def tag113 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 4, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 2, 4]), (101612, [0, 7, 5, 3, 1, 2, 4]), (36070, [0, 8, 3, 5, 1, 2, 4]), (36344, [0, 7, 6, 1, 2, 4, 3]), (36344, [0, 8, 6, 1, 2, 3, 4]), (481355, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad113 : checkPaddedMatrix 9 3872596043 66611884443086688322078 = true := by decide +kernel
private theorem tagOK113 : checkTags B113 models tag113 = true := by decide +kernel
private theorem deg113 : degree B113 0 = 4 := by decide +kernel
private theorem score113 : evalTaggedGroups groups B113 tag113 = -7761939583556620359967392 := by decide +kernel

theorem checked113 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 113))) < 0 := by
  change evalPreparedRows rows (matrix 9 3872596043) < 0
  have eq : B113 = matrix 9 3872596043 := paddedMatrix_eq pad113
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B113 tag113 deg113 modelsChecked tagOK113, score113]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B114 : AdjMatrix 9 := paddedMatrix 9 66630583182044195865118
private def tag114 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36070, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 4, 2, 3, 1]), (101752, [0, 8, 6, 2, 4, 1, 3]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad114 : checkPaddedMatrix 9 3877242955 66630583182044195865118 = true := by decide +kernel
private theorem tagOK114 : checkTags B114 models tag114 = true := by decide +kernel
private theorem deg114 : degree B114 0 = 4 := by decide +kernel
private theorem score114 : evalTaggedGroups groups B114 tag114 = -4319179473837887230754448 := by decide +kernel

theorem checked114 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 114))) < 0 := by
  change evalPreparedRows rows (matrix 9 3877242955) < 0
  have eq : B114 = matrix 9 3877242955 := paddedMatrix_eq pad114
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B114 tag114 deg114 modelsChecked tagOK114, score114]
  decide +kernel

private def B115 : AdjMatrix 9 := paddedMatrix 9 66630655239646806950430
private def tag115 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36070, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (101752, [0, 8, 6, 3, 4, 1, 2]), (101752, [0, 8, 7, 3, 4, 1, 2])]
  | _ => []

private theorem pad115 : checkPaddedMatrix 9 3877374027 66630655239646806950430 = true := by decide +kernel
private theorem tagOK115 : checkTags B115 models tag115 = true := by decide +kernel
private theorem deg115 : degree B115 0 = 4 := by decide +kernel
private theorem score115 : evalTaggedGroups groups B115 tag115 = -7562027870833044809096640 := by decide +kernel

theorem checked115 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 115))) < 0 := by
  change evalPreparedRows rows (matrix 9 3877374027) < 0
  have eq : B115 = matrix 9 3877374027 := paddedMatrix_eq pad115
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B115 tag115 deg115 modelsChecked tagOK115, score115]
  decide +kernel

end DegreeFourStarNinetyOne
