import DegreeFourStarNinetyTwoFastData

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B26 : AdjMatrix 9 := paddedMatrix 9 29240471901838953087518
private def tag26 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 2, 3, 4, 5]), (4171, [0, 1, 2, 3, 4, 6]), (4171, [0, 2, 1, 3, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (34028, [0, 5, 7, 1, 2, 3, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (34028, [0, 6, 7, 1, 2, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad26 : checkPaddedMatrix 9 1816268875 29240471901838953087518 = true := by decide +kernel
private theorem tagOK26 : checkTags B26 models tag26 = true := by decide +kernel
private theorem deg26 : degree B26 0 = 4 := by decide +kernel
private theorem score26 : evalOrbitTaggedGroups orbitGroups B26 tag26 = -336849235486109623324656 := by decide +kernel

theorem checked26 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 26))) < 0 := by
  change evalPreparedRows rows (matrix 9 1816268875) < 0
  have eq : B26 = matrix 9 1816268875 := paddedMatrix_eq pad26
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B26 tag26 deg26 modelsChecked tagOK26, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B26 tag26 tagOK26, score26]
  decide +kernel

private def B27 : AdjMatrix 9 := paddedMatrix 9 29295812063708508996126
private def tag27 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 2, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (34028, [0, 7, 5, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34028, [0, 7, 6, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad27 : checkPaddedMatrix 9 1828849739 29295812063708508996126 = true := by decide +kernel
private theorem tagOK27 : checkTags B27 models tag27 = true := by decide +kernel
private theorem deg27 : degree B27 0 = 4 := by decide +kernel
private theorem score27 : evalOrbitTaggedGroups orbitGroups B27 tag27 = -336871891866764986510608 := by decide +kernel

theorem checked27 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 27))) < 0 := by
  change evalPreparedRows rows (matrix 9 1828849739) < 0
  have eq : B27 = matrix 9 1828849739 := paddedMatrix_eq pad27
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B27 tag27 deg27 modelsChecked tagOK27, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B27 tag27 tagOK27, score27]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B28 : AdjMatrix 9 := paddedMatrix 9 29295812134077261546014
private def tag28 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 2, 3, 4, 5]), (4171, [0, 1, 2, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (34028, [0, 7, 5, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (34028, [0, 7, 6, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad28 : checkPaddedMatrix 9 1828851787 29295812134077261546014 = true := by decide +kernel
private theorem tagOK28 : checkTags B28 models tag28 = true := by decide +kernel
private theorem deg28 : degree B28 0 = 4 := by decide +kernel
private theorem score28 : evalOrbitTaggedGroups orbitGroups B28 tag28 = -336858392301295937927328 := by decide +kernel

theorem checked28 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 28))) < 0 := by
  change evalPreparedRows rows (matrix 9 1828851787) < 0
  have eq : B28 = matrix 9 1828851787 := paddedMatrix_eq pad28
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B28 tag28 deg28 modelsChecked tagOK28, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B28 tag28 tagOK28, score28]
  decide +kernel

private def B29 : AdjMatrix 9 := paddedMatrix 9 29296028735668884996638
private def tag29 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (34028, [0, 5, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 5, 1, 2, 3]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad29 : checkPaddedMatrix 9 1829257291 29296028735668884996638 = true := by decide +kernel
private theorem tagOK29 : checkTags B29 models tag29 = true := by decide +kernel
private theorem deg29 : degree B29 0 = 4 := by decide +kernel
private theorem score29 : evalOrbitTaggedGroups orbitGroups B29 tag29 = -336861862044720373663200 := by decide +kernel

theorem checked29 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 29))) < 0 := by
  change evalPreparedRows rows (matrix 9 1829257291) < 0
  have eq : B29 = matrix 9 1829257291 := paddedMatrix_eq pad29
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B29 tag29 deg29 modelsChecked tagOK29, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B29 tag29 tagOK29, score29]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B30 : AdjMatrix 9 := paddedMatrix 9 37816114151131002962462
private def tag30 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 2, 3, 4, 7]), (4171, [0, 1, 3, 2, 4, 8])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 2, 4, 5, 7, 1, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33955, [0, 2, 4, 6, 7, 1, 3]), (33955, [0, 3, 4, 6, 8, 1, 2]), (33955, [0, 2, 3, 8, 7, 1, 4])]
  | _ => []

private theorem pad30 : checkPaddedMatrix 9 2156413003 37816114151131002962462 = true := by decide +kernel
private theorem tagOK30 : checkTags B30 models tag30 = true := by decide +kernel
private theorem deg30 : degree B30 0 = 4 := by decide +kernel
private theorem score30 : evalOrbitTaggedGroups orbitGroups B30 tag30 = -336870109304877385949760 := by decide +kernel

theorem checked30 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 30))) < 0 := by
  change evalPreparedRows rows (matrix 9 2156413003) < 0
  have eq : B30 = matrix 9 2156413003 := paddedMatrix_eq pad30
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B30 tag30 deg30 modelsChecked tagOK30, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B30 tag30 tagOK30, score30]
  decide +kernel

private def B31 : AdjMatrix 9 := paddedMatrix 9 37926794624369319739934
private def tag31 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 4, 2, 3, 7]), (4171, [0, 1, 3, 2, 4, 8])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (33955, [0, 3, 4, 5, 8, 1, 2]), (33877, [0, 4, 6, 7, 1, 2, 3]), (33955, [0, 3, 4, 6, 8, 1, 2]), (33955, [0, 3, 4, 7, 8, 1, 2])]
  | _ => []

private theorem pad31 : checkPaddedMatrix 9 2181578827 37926794624369319739934 = true := by decide +kernel
private theorem tagOK31 : checkTags B31 models tag31 = true := by decide +kernel
private theorem deg31 : degree B31 0 = 4 := by decide +kernel
private theorem score31 : evalOrbitTaggedGroups orbitGroups B31 tag31 = -336869730438522645402864 := by decide +kernel

theorem checked31 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 31))) < 0 := by
  change evalPreparedRows rows (matrix 9 2181578827) < 0
  have eq : B31 = matrix 9 2181578827 := paddedMatrix_eq pad31
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B31 tag31 deg31 modelsChecked tagOK31, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B31 tag31 tagOK31, score31]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B32 : AdjMatrix 9 := paddedMatrix 9 47279149741366470705694
private def tag32 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 3, 2, 4, 6]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33955, [0, 3, 4, 5, 6, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad32 : checkPaddedMatrix 9 2697216075 47279149741366470705694 = true := by decide +kernel
private theorem tagOK32 : checkTags B32 models tag32 = true := by decide +kernel
private theorem deg32 : degree B32 0 = 4 := by decide +kernel
private theorem score32 : evalOrbitTaggedGroups orbitGroups B32 tag32 = -336869388284619063675168 := by decide +kernel

theorem checked32 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 32))) < 0 := by
  change evalPreparedRows rows (matrix 9 2697216075) < 0
  have eq : B32 = matrix 9 2697216075 := paddedMatrix_eq pad32
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B32 tag32 deg32 modelsChecked tagOK32, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B32 tag32 tagOK32, score32]
  decide +kernel

private def B33 : AdjMatrix 9 := paddedMatrix 9 47279728453918587814430
private def tag33 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 3, 2, 4, 6]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(34028, [0, 5, 6, 3, 4, 1, 2]), (36066, [0, 7, 4, 5, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 3, 2]), (36066, [0, 7, 3, 6, 1, 2, 4]), (33965, [0, 3, 8, 1, 6, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad33 : checkPaddedMatrix 9 2698264651 47279728453918587814430 = true := by decide +kernel
private theorem tagOK33 : checkTags B33 models tag33 = true := by decide +kernel
private theorem deg33 : degree B33 0 = 4 := by decide +kernel
private theorem score33 : evalOrbitTaggedGroups orbitGroups B33 tag33 = -336863416635937815592320 := by decide +kernel

theorem checked33 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 33))) < 0 := by
  change evalPreparedRows rows (matrix 9 2698264651) < 0
  have eq : B33 = matrix 9 2698264651 := paddedMatrix_eq pad33
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B33 tag33 deg33 modelsChecked tagOK33, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B33 tag33 tagOK33, score33]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B34 : AdjMatrix 9 := paddedMatrix 9 47279800016732410036766
private def tag34 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 2, 5, 3, 4]), (33965, [0, 1, 8, 3, 5, 2, 4]), (36216, [0, 6, 7, 2, 1, 3, 4]), (36216, [0, 6, 8, 3, 1, 2, 4]), (36216, [0, 8, 7, 1, 2, 3, 4])]
  | _ => []

private theorem pad34 : checkPaddedMatrix 9 2698381387 47279800016732410036766 = true := by decide +kernel
private theorem tagOK34 : checkTags B34 models tag34 = true := by decide +kernel
private theorem deg34 : degree B34 0 = 4 := by decide +kernel
private theorem score34 : evalOrbitTaggedGroups orbitGroups B34 tag34 = -336859818696733095112752 := by decide +kernel

theorem checked34 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 34))) < 0 := by
  change evalPreparedRows rows (matrix 9 2698381387) < 0
  have eq : B34 = matrix 9 2698381387 := paddedMatrix_eq pad34
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B34 tag34 deg34 modelsChecked tagOK34, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B34 tag34 tagOK34, score34]
  decide +kernel

private def B35 : AdjMatrix 9 := paddedMatrix 9 47316693504896975454750
private def tag35 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (33965, [0, 1, 8, 3, 5, 2, 4]), (36216, [0, 6, 7, 3, 1, 2, 4]), (36216, [0, 6, 8, 3, 1, 2, 4]), (34227, [0, 1, 3, 7, 8, 2, 4])]
  | _ => []

private theorem pad35 : checkPaddedMatrix 9 2706769995 47316693504896975454750 = true := by decide +kernel
private theorem tagOK35 : checkTags B35 models tag35 = true := by decide +kernel
private theorem deg35 : degree B35 0 = 4 := by decide +kernel
private theorem score35 : evalOrbitTaggedGroups orbitGroups B35 tag35 = -336854890063755987210144 := by decide +kernel

theorem checked35 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 35))) < 0 := by
  change evalPreparedRows rows (matrix 9 2706769995) < 0
  have eq : B35 = matrix 9 2706769995 := paddedMatrix_eq pad35
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B35 tag35 deg35 modelsChecked tagOK35, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B35 tag35 tagOK35, score35]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B36 : AdjMatrix 9 := paddedMatrix 9 47390009868199106429470
private def tag36 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 1, 4, 2, 3]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 3, 2, 4])]
  | 6 => [(33965, [0, 1, 6, 4, 5, 2, 3]), (33965, [0, 1, 7, 4, 5, 2, 3]), (33965, [0, 1, 8, 3, 5, 2, 4]), (34227, [0, 1, 4, 6, 7, 2, 3]), (36216, [0, 6, 8, 1, 3, 4, 2]), (36216, [0, 7, 8, 1, 3, 4, 2])]
  | _ => []

private theorem pad36 : checkPaddedMatrix 9 2722695243 47390009868199106429470 = true := by decide +kernel
private theorem tagOK36 : checkTags B36 models tag36 = true := by decide +kernel
private theorem deg36 : degree B36 0 = 4 := by decide +kernel
private theorem score36 : evalOrbitTaggedGroups orbitGroups B36 tag36 = -336856438062009691837632 := by decide +kernel

theorem checked36 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 36))) < 0 := by
  change evalPreparedRows rows (matrix 9 2722695243) < 0
  have eq : B36 = matrix 9 2722695243 := paddedMatrix_eq pad36
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B36 tag36 deg36 modelsChecked tagOK36, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B36 tag36 tagOK36, score36]
  decide +kernel

private def B37 : AdjMatrix 9 := paddedMatrix 9 56724532982471767441950
private def tag37 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 3, 4]), (34227, [0, 2, 3, 6, 8, 1, 4]), (36216, [0, 8, 7, 2, 1, 3, 4])]
  | _ => []

private theorem pad37 : checkPaddedMatrix 9 3235252299 56724532982471767441950 = true := by decide +kernel
private theorem tagOK37 : checkTags B37 models tag37 = true := by decide +kernel
private theorem deg37 : degree B37 0 = 4 := by decide +kernel
private theorem score37 : evalOrbitTaggedGroups orbitGroups B37 tag37 = -336863614135712717901312 := by decide +kernel

theorem checked37 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 37))) < 0 := by
  change evalPreparedRows rows (matrix 9 3235252299) < 0
  have eq : B37 = matrix 9 3235252299 := paddedMatrix_eq pad37
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B37 tag37 deg37 modelsChecked tagOK37, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B37 tag37 tagOK37, score37]
  decide +kernel

end DegreeFourStarNinetyTwo
