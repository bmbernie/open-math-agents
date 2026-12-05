import DegreeFourStarNinetyOneData

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B380 : AdjMatrix 9 := paddedMatrix 9 217635495543036480717342
private def tag380 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 4, 2, 3, 1]), (36076, [0, 7, 5, 4, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (34227, [0, 2, 3, 6, 7, 1, 4]), (36344, [0, 8, 6, 2, 3, 1, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad380 : checkPaddedMatrix 9 12441763915 217635495543036480717342 = true := by decide +kernel
private theorem tagOK380 : checkTags B380 models tag380 = true := by decide +kernel
private theorem deg380 : degree B380 0 = 4 := by decide +kernel
private theorem score380 : evalTaggedGroups groups B380 tag380 = -2024013582695819821733280 := by decide +kernel

theorem checked380 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 380))) < 0 := by
  change evalPreparedRows rows (matrix 9 12441763915) < 0
  have eq : B380 = matrix 9 12441763915 := paddedMatrix_eq pad380
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B380 tag380 deg380 modelsChecked tagOK380, score380]
  decide +kernel

private def B381 : AdjMatrix 9 := paddedMatrix 9 217840566952042992960030
private def tag381 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 1, 7, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 2, 4, 1, 3]), (33955, [0, 1, 4, 5, 7, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 6, 7, 1, 2, 3, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36070, [0, 8, 1, 7, 2, 3, 4])]
  | _ => []

private theorem pad381 : checkPaddedMatrix 9 12487639115 217840566952042992960030 = true := by decide +kernel
private theorem tagOK381 : checkTags B381 models tag381 = true := by decide +kernel
private theorem deg381 : degree B381 0 = 4 := by decide +kernel
private theorem score381 : evalTaggedGroups groups B381 tag381 = -1958430976975001154700368 := by decide +kernel

theorem checked381 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 381))) < 0 := by
  change evalPreparedRows rows (matrix 9 12487639115) < 0
  have eq : B381 = matrix 9 12487639115 := paddedMatrix_eq pad381
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B381 tag381 deg381 modelsChecked tagOK381, score381]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B382 : AdjMatrix 9 := paddedMatrix 9 217877242020015137817118
private def tag382 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 1, 2, 3, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33965, [0, 4, 6, 3, 5, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (101740, [0, 6, 7, 1, 2, 3, 4]), (101752, [0, 8, 6, 3, 4, 1, 2]), (36344, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad382 : checkPaddedMatrix 9 12495634507 217877242020015137817118 = true := by decide +kernel
private theorem tagOK382 : checkTags B382 models tag382 = true := by decide +kernel
private theorem deg382 : degree B382 0 = 4 := by decide +kernel
private theorem score382 : evalTaggedGroups groups B382 tag382 = -16602455511050045319486432 := by decide +kernel

theorem checked382 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 382))) < 0 := by
  change evalPreparedRows rows (matrix 9 12495634507) < 0
  have eq : B382 = matrix 9 12495634507 := paddedMatrix_eq pad382
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B382 tag382 deg382 modelsChecked tagOK382, score382]
  decide +kernel

private def B383 : AdjMatrix 9 := paddedMatrix 9 217895328471729184309790
private def tag383 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 2, 6, 1, 3, 4]), (1101, [0, 3, 7, 1, 2, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 2, 4, 5, 6, 1, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (101612, [0, 8, 5, 4, 1, 2, 3]), (34028, [0, 7, 6, 2, 3, 1, 4]), (36070, [0, 8, 2, 6, 1, 3, 4]), (36070, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad383 : checkPaddedMatrix 9 12499173451 217895328471729184309790 = true := by decide +kernel
private theorem tagOK383 : checkTags B383 models tag383 = true := by decide +kernel
private theorem deg383 : degree B383 0 = 4 := by decide +kernel
private theorem score383 : evalTaggedGroups groups B383 tag383 = -336852998852488583634144 := by decide +kernel

theorem checked383 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 383))) < 0 := by
  change evalPreparedRows rows (matrix 9 12499173451) < 0
  have eq : B383 = matrix 9 12499173451 := paddedMatrix_eq pad383
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B383 tag383 deg383 modelsChecked tagOK383, score383]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B384 : AdjMatrix 9 := paddedMatrix 9 217932185931079601259038
private def tag384 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (36066, [0, 7, 4, 5, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36076, [0, 7, 6, 1, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad384 : checkPaddedMatrix 9 12507496523 217932185931079601259038 = true := by decide +kernel
private theorem tagOK384 : checkTags B384 models tag384 = true := by decide +kernel
private theorem deg384 : degree B384 0 = 4 := by decide +kernel
private theorem score384 : evalTaggedGroups groups B384 tag384 = -20578201889640539932511280 := by decide +kernel

theorem checked384 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 384))) < 0 := by
  change evalPreparedRows rows (matrix 9 12507496523) < 0
  have eq : B384 = matrix 9 12507496523 := paddedMatrix_eq pad384
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B384 tag384 deg384 modelsChecked tagOK384, score384]
  decide +kernel

private def B385 : AdjMatrix 9 := paddedMatrix 9 217932764643631718367774
private def tag385 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (36066, [0, 7, 4, 5, 2, 3, 1]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36076, [0, 7, 6, 1, 2, 3, 4]), (36070, [0, 8, 1, 6, 2, 3, 4]), (36344, [0, 8, 7, 2, 3, 1, 4])]
  | _ => []

private theorem pad385 : checkPaddedMatrix 9 12508545099 217932764643631718367774 = true := by decide +kernel
private theorem tagOK385 : checkTags B385 models tag385 = true := by decide +kernel
private theorem deg385 : degree B385 0 = 4 := by decide +kernel
private theorem score385 : evalTaggedGroups groups B385 tag385 = -336864080193703274085840 := by decide +kernel

theorem checked385 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 385))) < 0 := by
  change evalPreparedRows rows (matrix 9 12508545099) < 0
  have eq : B385 = matrix 9 12508545099 := paddedMatrix_eq pad385
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B385 tag385 deg385 modelsChecked tagOK385, score385]
  decide +kernel

end DegreeFourStarNinetyOne

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B386 : AdjMatrix 9 := paddedMatrix 9 218005972916153352618526
private def tag386 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 5, 6, 2, 3]), (33965, [0, 4, 7, 2, 5, 1, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36076, [0, 7, 6, 1, 2, 4, 3]), (36070, [0, 8, 1, 6, 2, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad386 : checkPaddedMatrix 9 12524273739 218005972916153352618526 = true := by decide +kernel
private theorem tagOK386 : checkTags B386 models tag386 = true := by decide +kernel
private theorem deg386 : degree B386 0 = 4 := by decide +kernel
private theorem score386 : evalTaggedGroups groups B386 tag386 = -6563841191037017728671024 := by decide +kernel

theorem checked386 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 386))) < 0 := by
  change evalPreparedRows rows (matrix 9 12524273739) < 0
  have eq : B386 = matrix 9 12524273739 := paddedMatrix_eq pad386
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B386 tag386 deg386 modelsChecked tagOK386, score386]
  decide +kernel

private def B387 : AdjMatrix 9 := paddedMatrix 9 218006551628705469727262
private def tag387 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(1101, [0, 4, 5, 1, 2, 3]), (1101, [0, 1, 6, 2, 3, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1246, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 4, 2, 3]), (33965, [0, 4, 7, 2, 5, 1, 3]), (101612, [0, 8, 5, 4, 1, 2, 3]), (36076, [0, 7, 6, 1, 2, 4, 3]), (36070, [0, 8, 1, 6, 2, 3, 4]), (101752, [0, 8, 7, 2, 4, 1, 3])]
  | _ => []

private theorem pad387 : checkPaddedMatrix 9 12525322315 218006551628705469727262 = true := by decide +kernel
private theorem tagOK387 : checkTags B387 models tag387 = true := by decide +kernel
private theorem deg387 : degree B387 0 = 4 := by decide +kernel
private theorem score387 : evalTaggedGroups groups B387 tag387 = -4948260561534114573206256 := by decide +kernel

theorem checked387 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 387))) < 0 := by
  change evalPreparedRows rows (matrix 9 12525322315) < 0
  have eq : B387 = matrix 9 12525322315 := paddedMatrix_eq pad387
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B387 tag387 deg387 modelsChecked tagOK387, score387]
  decide +kernel

end DegreeFourStarNinetyOne
