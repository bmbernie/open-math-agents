import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B316 : AdjMatrix 9 := paddedMatrix 9 179542457876623596651038
private def tag316 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 4, 6, 1, 3, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36216, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad316 : checkPaddedMatrix 9 10222059595 179542457876623596651038 = true := by decide +kernel
private theorem tagOK316 : checkTags B316 models tag316 = true := by decide +kernel
private theorem deg316 : degree B316 0 = 4 := by decide +kernel
private theorem score316 : evalTaggedGroups groups B316 tag316 = -336858636282961695531984 := by decide +kernel

theorem checked316 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 316))) < 0 := by
  change evalPreparedRows rows (matrix 9 10222059595) < 0
  have eq : B316 = matrix 9 10222059595 := paddedMatrix_eq pad316
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B316 tag316 deg316 modelsChecked tagOK316, score316]
  decide +kernel

private def B317 : AdjMatrix 9 := paddedMatrix 9 179542892469598181327390
private def tag317 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 3, 7, 1, 6, 2, 4]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36216, [0, 7, 8, 1, 2, 3, 4])]
  | _ => []

private theorem pad317 : checkPaddedMatrix 9 10222846027 179542892469598181327390 = true := by decide +kernel
private theorem tagOK317 : checkTags B317 models tag317 = true := by decide +kernel
private theorem deg317 : degree B317 0 = 4 := by decide +kernel
private theorem score317 : evalTaggedGroups groups B317 tag317 = -336866661514006340735376 := by decide +kernel

theorem checked317 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 317))) < 0 := by
  change evalPreparedRows rows (matrix 9 10222846027) < 0
  have eq : B317 = matrix 9 10222846027 := paddedMatrix_eq pad317
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B317 tag317 deg317 modelsChecked tagOK317, score317]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B318 : AdjMatrix 9 := paddedMatrix 9 179597797833953933394462
private def tag318 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (33955, [0, 3, 4, 7, 5, 1, 2]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad318 : checkPaddedMatrix 9 10234634315 179597797833953933394462 = true := by decide +kernel
private theorem tagOK318 : checkTags B318 models tag318 = true := by decide +kernel
private theorem deg318 : degree B318 0 = 4 := by decide +kernel
private theorem score318 : evalTaggedGroups groups B318 tag318 = -11785825850499040454101440 := by decide +kernel

theorem checked318 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 318))) < 0 := by
  change evalPreparedRows rows (matrix 9 10234634315) < 0
  have eq : B318 = matrix 9 10234634315 := paddedMatrix_eq pad318
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B318 tag318 deg318 modelsChecked tagOK318, score318]
  decide +kernel

private def B319 : AdjMatrix 9 := paddedMatrix 9 179598376546506050503198
private def tag319 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 4, 6, 1, 2, 3]), (1101, [0, 4, 7, 1, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (33955, [0, 3, 4, 7, 5, 1, 2]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad319 : checkPaddedMatrix 9 10235682891 179598376546506050503198 = true := by decide +kernel
private theorem tagOK319 : checkTags B319 models tag319 = true := by decide +kernel
private theorem deg319 : degree B319 0 = 4 := by decide +kernel
private theorem score319 : evalTaggedGroups groups B319 tag319 = -336857054136211716375600 := by decide +kernel

theorem checked319 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 319))) < 0 := by
  change evalPreparedRows rows (matrix 9 10235682891) < 0
  have eq : B319 = matrix 9 10235682891 := paddedMatrix_eq pad319
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B319 tag319 deg319 modelsChecked tagOK319, score319]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B320 : AdjMatrix 9 := paddedMatrix 9 179616100742119815578142
private def tag320 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad320 : checkPaddedMatrix 9 10238574667 179616100742119815578142 = true := by decide +kernel
private theorem tagOK320 : checkTags B320 models tag320 = true := by decide +kernel
private theorem deg320 : degree B320 0 = 4 := by decide +kernel
private theorem score320 : evalTaggedGroups groups B320 tag320 = -336859170469390274972688 := by decide +kernel

theorem checked320 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 320))) < 0 := by
  change evalPreparedRows rows (matrix 9 10238574667) < 0
  have eq : B320 = matrix 9 10238574667 := paddedMatrix_eq pad320
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B320 tag320 deg320 modelsChecked tagOK320, score320]
  decide +kernel

private def B321 : AdjMatrix 9 := paddedMatrix 9 179616244861697348010526
private def tag321 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 4, 6, 1, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (33965, [0, 4, 7, 1, 6, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad321 : checkPaddedMatrix 9 10238836811 179616244861697348010526 = true := by decide +kernel
private theorem tagOK321 : checkTags B321 models tag321 = true := by decide +kernel
private theorem deg321 : degree B321 0 = 4 := by decide +kernel
private theorem score321 : evalTaggedGroups groups B321 tag321 = -336855840146307379399248 := by decide +kernel

theorem checked321 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 321))) < 0 := by
  change evalPreparedRows rows (matrix 9 10238836811) < 0
  have eq : B321 = matrix 9 10238836811 := paddedMatrix_eq pad321
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B321 tag321 deg321 modelsChecked tagOK321, score321]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B322 : AdjMatrix 9 := paddedMatrix 9 179616679454671932686878
private def tag322 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 3, 6, 1, 2, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36076, [0, 8, 5, 4, 1, 2, 3]), (36066, [0, 7, 3, 6, 1, 4, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad322 : checkPaddedMatrix 9 10239623243 179616679454671932686878 = true := by decide +kernel
private theorem tagOK322 : checkTags B322 models tag322 = true := by decide +kernel
private theorem deg322 : degree B322 0 = 4 := by decide +kernel
private theorem score322 : evalTaggedGroups groups B322 tag322 = -336853530469781647233120 := by decide +kernel

theorem checked322 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 322))) < 0 := by
  change evalPreparedRows rows (matrix 9 10239623243) < 0
  have eq : B322 = matrix 9 10239623243 := paddedMatrix_eq pad322
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B322 tag322 deg322 modelsChecked tagOK322, score322]
  decide +kernel

private def B323 : AdjMatrix 9 := paddedMatrix 9 179782596276069534695966
private def tag323 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 3, 5, 1, 2, 4]), (1101, [0, 1, 6, 2, 3, 4]), (1101, [0, 2, 7, 1, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 3, 2, 4]), (34028, [0, 5, 7, 2, 3, 1, 4]), (36076, [0, 8, 5, 3, 1, 2, 4]), (33955, [0, 1, 2, 7, 6, 3, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (33965, [0, 2, 8, 1, 7, 3, 4])]
  | _ => []

private theorem pad323 : checkPaddedMatrix 9 10277167179 179782596276069534695966 = true := by decide +kernel
private theorem tagOK323 : checkTags B323 models tag323 = true := by decide +kernel
private theorem deg323 : degree B323 0 = 4 := by decide +kernel
private theorem score323 : evalTaggedGroups groups B323 tag323 = -336870925504588118107872 := by decide +kernel

theorem checked323 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 323))) < 0 := by
  change evalPreparedRows rows (matrix 9 10277167179) < 0
  have eq : B323 = matrix 9 10277167179 := paddedMatrix_eq pad323
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B323 tag323 deg323 modelsChecked tagOK323, score323]
  decide +kernel

end DegreeFourStarNinetyOne
