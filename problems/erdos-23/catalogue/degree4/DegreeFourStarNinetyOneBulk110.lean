import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B220 : AdjMatrix 9 := paddedMatrix 9 141800337955477468430878
private def tag220 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36066, [0, 6, 1, 5, 2, 3, 4]), (36070, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36344, [0, 7, 6, 2, 3, 1, 4]), (101880, [0, 8, 6, 2, 3, 1, 4]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad220 : checkPaddedMatrix 9 8082819147 141800337955477468430878 = true := by decide +kernel
private theorem tagOK220 : checkTags B220 models tag220 = true := by decide +kernel
private theorem deg220 : degree B220 0 = 4 := by decide +kernel
private theorem score220 : evalTaggedGroups groups B220 tag220 = -1455746487299464059801360 := by decide +kernel

theorem checked220 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 220))) < 0 := by
  change evalPreparedRows rows (matrix 9 8082819147) < 0
  have eq : B220 = matrix 9 8082819147 := paddedMatrix_eq pad220
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B220 tag220 deg220 modelsChecked tagOK220, score220]
  decide +kernel

private def B221 : AdjMatrix 9 := paddedMatrix 9 141800554768175341175326
private def tag221 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 2, 4, 1, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36216, [0, 6, 5, 4, 2, 3, 1]), (101752, [0, 7, 5, 2, 4, 1, 3]), (101880, [0, 8, 5, 2, 4, 1, 3]), (101752, [0, 7, 6, 3, 4, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad221 : checkPaddedMatrix 9 8083230795 141800554768175341175326 = true := by decide +kernel
private theorem tagOK221 : checkTags B221 models tag221 = true := by decide +kernel
private theorem deg221 : degree B221 0 = 4 := by decide +kernel
private theorem score221 : evalTaggedGroups groups B221 tag221 = -2403639860316517642227120 := by decide +kernel

theorem checked221 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 221))) < 0 := by
  change evalPreparedRows rows (matrix 9 8083230795) < 0
  have eq : B221 = matrix 9 8083230795 := paddedMatrix_eq pad221
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B221 tag221 deg221 modelsChecked tagOK221, score221]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B222 : AdjMatrix 9 := paddedMatrix 9 141800554908917116109342
private def tag222 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 3, 4, 1, 2]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34227, [0, 3, 4, 5, 6, 1, 2]), (101752, [0, 7, 5, 3, 4, 1, 2]), (101880, [0, 8, 5, 3, 4, 1, 2]), (101752, [0, 7, 6, 3, 4, 1, 2]), (101880, [0, 8, 6, 3, 4, 1, 2]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad222 : checkPaddedMatrix 9 8083234891 141800554908917116109342 = true := by decide +kernel
private theorem tagOK222 : checkTags B222 models tag222 = true := by decide +kernel
private theorem deg222 : degree B222 0 = 4 := by decide +kernel
private theorem score222 : evalTaggedGroups groups B222 tag222 = -4548523830764606906851152 := by decide +kernel

theorem checked222 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 222))) < 0 := by
  change evalPreparedRows rows (matrix 9 8083234891) < 0
  have eq : B222 = matrix 9 8083234891 := paddedMatrix_eq pad222
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B222 tag222 deg222 modelsChecked tagOK222, score222]
  decide +kernel

private def B223 : AdjMatrix 9 := paddedMatrix 9 141800809357889442906654
private def tag223 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 3, 4, 1, 2]), (1118, [0, 6, 1, 2, 3, 4]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101740, [0, 5, 6, 1, 2, 3, 4]), (101752, [0, 7, 5, 3, 4, 1, 2]), (101880, [0, 8, 5, 3, 4, 1, 2]), (36344, [0, 7, 6, 1, 2, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad223 : checkPaddedMatrix 9 8083693643 141800809357889442906654 = true := by decide +kernel
private theorem tagOK223 : checkTags B223 models tag223 = true := by decide +kernel
private theorem deg223 : degree B223 0 = 4 := by decide +kernel
private theorem score223 : evalTaggedGroups groups B223 tag223 = -2657879852572093603544064 := by decide +kernel

theorem checked223 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 223))) < 0 := by
  change evalPreparedRows rows (matrix 9 8083693643) < 0
  have eq : B223 = matrix 9 8083693643 := paddedMatrix_eq pad223
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B223 tag223 deg223 modelsChecked tagOK223, score223]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B224 : AdjMatrix 9 := paddedMatrix 9 141800916668029585539614
private def tag224 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1118, [0, 6, 2, 3, 1, 4]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36070, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (36344, [0, 7, 6, 2, 3, 1, 4]), (101880, [0, 8, 6, 2, 3, 1, 4]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad224 : checkPaddedMatrix 9 8083867723 141800916668029585539614 = true := by decide +kernel
private theorem tagOK224 : checkTags B224 models tag224 = true := by decide +kernel
private theorem deg224 : degree B224 0 = 4 := by decide +kernel
private theorem score224 : evalTaggedGroups groups B224 tag224 = -6231886335900213371235216 := by decide +kernel

theorem checked224 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 224))) < 0 := by
  change evalPreparedRows rows (matrix 9 8083867723) < 0
  have eq : B224 = matrix 9 8083867723 := paddedMatrix_eq pad224
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B224 tag224 deg224 modelsChecked tagOK224, score224]
  decide +kernel

private def B225 : AdjMatrix 9 := paddedMatrix 9 141801204902803783762462
private def tag225 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (1246, [0, 6, 2, 3, 4, 1]), (1246, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101612, [0, 6, 5, 1, 2, 3, 4]), (36070, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (481355, [0, 2, 3, 1, 4, 6, 7]), (105976, [0, 8, 6, 2, 3, 4, 1]), (105976, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad225 : checkPaddedMatrix 9 8084392011 141801204902803783762462 = true := by decide +kernel
private theorem tagOK225 : checkTags B225 models tag225 = true := by decide +kernel
private theorem deg225 : degree B225 0 = 4 := by decide +kernel
private theorem score225 : evalTaggedGroups groups B225 tag225 = -710902579213441285761312 := by decide +kernel

theorem checked225 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 225))) < 0 := by
  change evalPreparedRows rows (matrix 9 8084392011) < 0
  have eq : B225 = matrix 9 8084392011 := paddedMatrix_eq pad225
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B225 tag225 deg225 modelsChecked tagOK225, score225]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B226 : AdjMatrix 9 := paddedMatrix 9 141818712721104755360286
private def tag226 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 2, 5, 1, 3, 4]), (1101, [0, 3, 6, 1, 2, 4]), (1101, [0, 4, 7, 1, 2, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 3, 6, 5, 1, 4]), (33955, [0, 2, 4, 7, 5, 1, 3]), (101606, [0, 8, 2, 5, 1, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (101606, [0, 8, 3, 6, 1, 2, 4]), (101606, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad226 : checkPaddedMatrix 9 8086884427 141818712721104755360286 = true := by decide +kernel
private theorem tagOK226 : checkTags B226 models tag226 = true := by decide +kernel
private theorem deg226 : degree B226 0 = 4 := by decide +kernel
private theorem score226 : evalTaggedGroups groups B226 tag226 = -336854428245095117378112 := by decide +kernel

theorem checked226 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 226))) < 0 := by
  change evalPreparedRows rows (matrix 9 8086884427) < 0
  have eq : B226 = matrix 9 8086884427 := paddedMatrix_eq pad226
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B226 tag226 deg226 modelsChecked tagOK226, score226]
  decide +kernel

private def B227 : AdjMatrix 9 := paddedMatrix 9 141818857265093767725598
private def tag227 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (33877, [0, 4, 6, 7, 1, 2, 3]), (101606, [0, 8, 4, 6, 1, 2, 3]), (101606, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad227 : checkPaddedMatrix 9 8087158859 141818857265093767725598 = true := by decide +kernel
private theorem tagOK227 : checkTags B227 models tag227 = true := by decide +kernel
private theorem deg227 : degree B227 0 = 4 := by decide +kernel
private theorem score227 : evalTaggedGroups groups B227 tag227 = -13603860194331131829128016 := by decide +kernel

theorem checked227 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 227))) < 0 := by
  change evalPreparedRows rows (matrix 9 8087158859) < 0
  have eq : B227 = matrix 9 8087158859 := paddedMatrix_eq pad227
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B227 tag227 deg227 modelsChecked tagOK227, score227]
  decide +kernel

end DegreeFourStarNinetyOne
