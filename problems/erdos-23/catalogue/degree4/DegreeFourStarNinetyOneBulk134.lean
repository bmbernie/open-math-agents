import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B268 : AdjMatrix 9 := paddedMatrix 9 141948201068634436993566
private def tag268 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 2, 3, 4, 1]), (1246, [0, 6, 2, 3, 4, 1]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(473163, [0, 2, 3, 4, 1, 5, 6]), (105976, [0, 7, 5, 2, 3, 4, 1]), (105976, [0, 8, 5, 2, 3, 4, 1]), (105976, [0, 7, 6, 2, 3, 4, 1]), (105976, [0, 8, 6, 2, 3, 4, 1]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad268 : checkPaddedMatrix 9 8116924491 141948201068634436993566 = true := by decide +kernel
private theorem tagOK268 : checkTags B268 models tag268 = true := by decide +kernel
private theorem deg268 : degree B268 0 = 4 := by decide +kernel
private theorem score268 : evalTaggedGroups groups B268 tag268 = -738366658950998416785408 := by decide +kernel

theorem checked268 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 268))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116924491) < 0
  have eq : B268 = matrix 9 8116924491 := paddedMatrix_eq pad268
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B268 tag268 deg268 modelsChecked tagOK268, score268]
  decide +kernel

private def B269 : AdjMatrix 9 := paddedMatrix 9 141948236180434455085598
private def tag269 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 1, 5, 2, 3, 4]), (3294, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101606, [0, 6, 1, 5, 2, 3, 4]), (101606, [0, 7, 1, 5, 2, 3, 4]), (101606, [0, 8, 1, 5, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 6, 7]), (1013835, [0, 1, 2, 3, 4, 6, 8]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad269 : checkPaddedMatrix 9 8116963403 141948236180434455085598 = true := by decide +kernel
private theorem tagOK269 : checkTags B269 models tag269 = true := by decide +kernel
private theorem deg269 : degree B269 0 = 4 := by decide +kernel
private theorem score269 : evalTaggedGroups groups B269 tag269 = -6710040817608721421154816 := by decide +kernel

theorem checked269 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 269))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116963403) < 0
  have eq : B269 = matrix 9 8116963403 := paddedMatrix_eq pad269
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B269 tag269 deg269 modelsChecked tagOK269, score269]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B270 : AdjMatrix 9 := paddedMatrix 9 141948236321171951829534
private def tag270 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 2, 3, 4]), (3294, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101880, [0, 6, 5, 1, 2, 3, 4]), (101880, [0, 7, 5, 1, 2, 3, 4]), (101880, [0, 8, 5, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 6, 7]), (1013835, [0, 1, 2, 3, 4, 6, 8]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad270 : checkPaddedMatrix 9 8116967499 141948236321171951829534 = true := by decide +kernel
private theorem tagOK270 : checkTags B270 models tag270 = true := by decide +kernel
private theorem deg270 : degree B270 0 = 4 := by decide +kernel
private theorem score270 : evalTaggedGroups groups B270 tag270 = -3439451143362307552480800 := by decide +kernel

theorem checked270 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 270))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116967499) < 0
  have eq : B270 = matrix 9 8116967499 := paddedMatrix_eq pad270
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B270 tag270 deg270 modelsChecked tagOK270, score270]
  decide +kernel

private def B271 : AdjMatrix 9 := paddedMatrix 9 141948236602651223507486
private def tag271 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1246, [0, 5, 1, 2, 3, 4]), (3294, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(105976, [0, 6, 5, 1, 2, 3, 4]), (105976, [0, 7, 5, 1, 2, 3, 4]), (105976, [0, 8, 5, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 6, 7]), (1013835, [0, 1, 2, 3, 4, 6, 8]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad271 : checkPaddedMatrix 9 8116975691 141948236602651223507486 = true := by decide +kernel
private theorem tagOK271 : checkTags B271 models tag271 = true := by decide +kernel
private theorem deg271 : degree B271 0 = 4 := by decide +kernel
private theorem score271 : evalTaggedGroups groups B271 tag271 = -336850255330750355309568 := by decide +kernel

theorem checked271 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 271))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116975691) < 0
  have eq : B271 = matrix 9 8116975691 := paddedMatrix_eq pad271
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B271 tag271 deg271 modelsChecked tagOK271, score271]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B272 : AdjMatrix 9 := paddedMatrix 9 141948237167800200184350
private def tag272 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(3294, [0, 5, 1, 2, 3, 4]), (3294, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(1013835, [0, 1, 2, 3, 4, 5, 6]), (1013835, [0, 1, 2, 3, 4, 5, 7]), (1013835, [0, 1, 2, 3, 4, 5, 8]), (1013835, [0, 1, 2, 3, 4, 6, 7]), (1013835, [0, 1, 2, 3, 4, 6, 8]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad272 : checkPaddedMatrix 9 8116992075 141948237167800200184350 = true := by decide +kernel
private theorem tagOK272 : checkTags B272 models tag272 = true := by decide +kernel
private theorem deg272 : degree B272 0 = 4 := by decide +kernel
private theorem score272 : evalTaggedGroups groups B272 tag272 = -336850930298880000000000 := by decide +kernel

theorem checked272 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 272))) < 0 := by
  change evalPreparedRows rows (matrix 9 8116992075) < 0
  have eq : B272 = matrix 9 8116992075 := paddedMatrix_eq pad272
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B272 tag272 deg272 modelsChecked tagOK272, score272]
  decide +kernel

private def B273 : AdjMatrix 9 := paddedMatrix 9 141948382754126235664926
private def tag273 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1118, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 3, 1, 2, 4]), (101606, [0, 7, 3, 5, 1, 2, 4]), (101606, [0, 8, 3, 5, 1, 2, 4]), (101880, [0, 7, 6, 1, 2, 3, 4]), (101880, [0, 8, 6, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad273 : checkPaddedMatrix 9 8117231691 141948382754126235664926 = true := by decide +kernel
private theorem tagOK273 : checkTags B273 models tag273 = true := by decide +kernel
private theorem deg273 : degree B273 0 = 4 := by decide +kernel
private theorem score273 : evalTaggedGroups groups B273 tag273 = -10574062340511121963166304 := by decide +kernel

theorem checked273 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 273))) < 0 := by
  change evalPreparedRows rows (matrix 9 8117231691) < 0
  have eq : B273 = matrix 9 8117231691 := paddedMatrix_eq pad273
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B273 tag273 deg273 modelsChecked tagOK273, score273]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B274 : AdjMatrix 9 := paddedMatrix 9 141948491194564331651614
private def tag274 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1118, [0, 5, 1, 4, 2, 3]), (1118, [0, 6, 2, 3, 1, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101740, [0, 6, 5, 1, 4, 2, 3]), (101880, [0, 7, 5, 1, 4, 2, 3]), (101880, [0, 8, 5, 1, 4, 2, 3]), (101880, [0, 7, 6, 2, 3, 1, 4]), (101880, [0, 8, 6, 2, 3, 1, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad274 : checkPaddedMatrix 9 8117438539 141948491194564331651614 = true := by decide +kernel
private theorem tagOK274 : checkTags B274 models tag274 = true := by decide +kernel
private theorem deg274 : degree B274 0 = 4 := by decide +kernel
private theorem score274 : evalTaggedGroups groups B274 tag274 = -5013562293516208544980416 := by decide +kernel

theorem checked274 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 274))) < 0 := by
  change evalPreparedRows rows (matrix 9 8117438539) < 0
  have eq : B274 = matrix 9 8117438539 := paddedMatrix_eq pad274
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B274 tag274 deg274 modelsChecked tagOK274, score274]
  decide +kernel

private def B275 : AdjMatrix 9 := paddedMatrix 9 141948527152992606454302
private def tag275 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1246, [0, 6, 1, 2, 3, 4]), (3294, [0, 7, 1, 2, 3, 4]), (3294, [0, 8, 1, 2, 3, 4])]
  | 6 => [(101612, [0, 6, 5, 4, 1, 2, 3]), (101606, [0, 7, 4, 5, 1, 2, 3]), (101606, [0, 8, 4, 5, 1, 2, 3]), (105976, [0, 7, 6, 1, 2, 3, 4]), (105976, [0, 8, 6, 1, 2, 3, 4]), (1013835, [0, 1, 2, 3, 4, 7, 8])]
  | _ => []

private theorem pad275 : checkPaddedMatrix 9 8117502027 141948527152992606454302 = true := by decide +kernel
private theorem tagOK275 : checkTags B275 models tag275 = true := by decide +kernel
private theorem deg275 : degree B275 0 = 4 := by decide +kernel
private theorem score275 : evalTaggedGroups groups B275 tag275 = -2590573764891027877715232 := by decide +kernel

theorem checked275 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 275))) < 0 := by
  change evalPreparedRows rows (matrix 9 8117502027) < 0
  have eq : B275 = matrix 9 8117502027 := paddedMatrix_eq pad275
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B275 tag275 deg275 modelsChecked tagOK275, score275]
  decide +kernel

end DegreeFourStarNinetyOne
