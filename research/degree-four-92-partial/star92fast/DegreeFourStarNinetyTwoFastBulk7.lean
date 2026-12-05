import DegreeFourStarNinetyTwoFastData

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B14 : AdjMatrix 9 := paddedMatrix 9 28703174381543553942046
private def tag14 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 2, 1, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 1, 5, 6, 2, 3, 4]), (34028, [0, 7, 5, 1, 3, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad14 : checkPaddedMatrix 9 1694566475 28703174381543553942046 = true := by decide +kernel
private theorem tagOK14 : checkTags B14 models tag14 = true := by decide +kernel
private theorem deg14 : degree B14 0 = 4 := by decide +kernel
private theorem score14 : evalOrbitTaggedGroups orbitGroups B14 tag14 = -336867533597572473591072 := by decide +kernel

theorem checked14 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 14))) < 0 := by
  change evalPreparedRows rows (matrix 9 1694566475) < 0
  have eq : B14 = matrix 9 1694566475 := paddedMatrix_eq pad14
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B14 tag14 deg14 modelsChecked tagOK14, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B14 tag14 tagOK14, score14]
  decide +kernel

private def B15 : AdjMatrix 9 := paddedMatrix 9 28703174451912306491934
private def tag15 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 2, 3, 4, 5]), (4171, [0, 2, 1, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 5, 6, 3, 4]), (34028, [0, 7, 5, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad15 : checkPaddedMatrix 9 1694568523 28703174451912306491934 = true := by decide +kernel
private theorem tagOK15 : checkTags B15 models tag15 = true := by decide +kernel
private theorem deg15 : degree B15 0 = 4 := by decide +kernel
private theorem score15 : evalOrbitTaggedGroups orbitGroups B15 tag15 = -9714700461912254561354112 := by decide +kernel

theorem checked15 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 15))) < 0 := by
  change evalPreparedRows rows (matrix 9 1694568523) < 0
  have eq : B15 = matrix 9 1694568523 := paddedMatrix_eq pad15
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B15 tag15 deg15 modelsChecked tagOK15, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B15 tag15 tagOK15, score15]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B16 : AdjMatrix 9 := paddedMatrix 9 28703753164464423600670
private def tag16 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 2, 3, 4, 5]), (4171, [0, 2, 1, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 5, 6, 1, 2, 3, 4]), (34028, [0, 7, 5, 2, 3, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33955, [0, 1, 3, 7, 6, 2, 4]), (33965, [0, 1, 8, 2, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad16 : checkPaddedMatrix 9 1695617099 28703753164464423600670 = true := by decide +kernel
private theorem tagOK16 : checkTags B16 models tag16 = true := by decide +kernel
private theorem deg16 : degree B16 0 = 4 := by decide +kernel
private theorem score16 : evalOrbitTaggedGroups orbitGroups B16 tag16 = -336850078827380465219760 := by decide +kernel

theorem checked16 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 16))) < 0 := by
  change evalPreparedRows rows (matrix 9 1695617099) < 0
  have eq : B16 = matrix 9 1695617099 := paddedMatrix_eq pad16
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B16 tag16 deg16 modelsChecked tagOK16, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B16 tag16 tagOK16, score16]
  decide +kernel

private def B17 : AdjMatrix 9 := paddedMatrix 9 28777648165569069203998
private def tag17 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 3, 2, 4, 6]), (4171, [0, 1, 4, 2, 3, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 3, 2, 4]), (34028, [0, 7, 5, 1, 4, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad17 : checkPaddedMatrix 9 1712588875 28777648165569069203998 = true := by decide +kernel
private theorem tagOK17 : checkTags B17 models tag17 = true := by decide +kernel
private theorem deg17 : degree B17 0 = 4 := by decide +kernel
private theorem score17 : evalOrbitTaggedGroups orbitGroups B17 tag17 = -336856535951585553440928 := by decide +kernel

theorem checked17 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 17))) < 0 := by
  change evalPreparedRows rows (matrix 9 1712588875) < 0
  have eq : B17 = matrix 9 1712588875 := paddedMatrix_eq pad17
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B17 tag17 deg17 modelsChecked tagOK17, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B17 tag17 tagOK17, score17]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B18 : AdjMatrix 9 := paddedMatrix 9 28777792285146601636382
private def tag18 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 4, 2, 3, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 4, 2, 3]), (34028, [0, 7, 5, 1, 4, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad18 : checkPaddedMatrix 9 1712851019 28777792285146601636382 = true := by decide +kernel
private theorem tagOK18 : checkTags B18 models tag18 = true := by decide +kernel
private theorem deg18 : degree B18 0 = 4 := by decide +kernel
private theorem score18 : evalOrbitTaggedGroups orbitGroups B18 tag18 = -27852199135653483553860864 := by decide +kernel

theorem checked18 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 18))) < 0 := by
  change evalPreparedRows rows (matrix 9 1712851019) < 0
  have eq : B18 = matrix 9 1712851019 := paddedMatrix_eq pad18
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B18 tag18 deg18 modelsChecked tagOK18, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B18 tag18 tagOK18, score18]
  decide +kernel

private def B19 : AdjMatrix 9 := paddedMatrix 9 28814613711310576566814
private def tag19 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36076, [0, 7, 5, 1, 2, 4, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (36216, [0, 7, 6, 2, 3, 4, 1]), (36216, [0, 6, 8, 2, 1, 3, 4]), (36216, [0, 7, 8, 2, 1, 4, 3])]
  | _ => []

private theorem pad19 : checkPaddedMatrix 9 1721108555 28814613711310576566814 = true := by decide +kernel
private theorem tagOK19 : checkTags B19 models tag19 = true := by decide +kernel
private theorem deg19 : degree B19 0 = 4 := by decide +kernel
private theorem score19 : evalOrbitTaggedGroups orbitGroups B19 tag19 = -336859616071338621179328 := by decide +kernel

theorem checked19 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 19))) < 0 := by
  change evalPreparedRows rows (matrix 9 1721108555) < 0
  have eq : B19 = matrix 9 1721108555 := paddedMatrix_eq pad19
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B19 tag19 deg19 modelsChecked tagOK19, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B19 tag19 tagOK19, score19]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B20 : AdjMatrix 9 := paddedMatrix 9 28814757830888108999198
private def tag20 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 2, 4, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34227, [0, 2, 4, 6, 7, 1, 3]), (36216, [0, 6, 8, 2, 1, 4, 3]), (36216, [0, 7, 8, 2, 1, 4, 3])]
  | _ => []

private theorem pad20 : checkPaddedMatrix 9 1721370699 28814757830888108999198 = true := by decide +kernel
private theorem tagOK20 : checkTags B20 models tag20 = true := by decide +kernel
private theorem deg20 : degree B20 0 = 4 := by decide +kernel
private theorem score20 : evalOrbitTaggedGroups orbitGroups B20 tag20 = -336852066797539916831280 := by decide +kernel

theorem checked20 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 20))) < 0 := by
  change evalPreparedRows rows (matrix 9 1721370699) < 0
  have eq : B20 = matrix 9 1721370699 := paddedMatrix_eq pad20
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B20 tag20 deg20 modelsChecked tagOK20, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B20 tag20 tagOK20, score20]
  decide +kernel

private def B21 : AdjMatrix 9 := paddedMatrix 9 28945319493059972891166
private def tag21 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 2, 3, 4, 5]), (4171, [0, 1, 2, 3, 4, 6]), (4171, [0, 2, 1, 3, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (33955, [0, 1, 2, 5, 7, 3, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (34028, [0, 6, 7, 1, 2, 3, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (33965, [0, 1, 8, 2, 7, 3, 4])]
  | _ => []

private theorem pad21 : checkPaddedMatrix 9 1749160011 28945319493059972891166 = true := by decide +kernel
private theorem tagOK21 : checkTags B21 models tag21 = true := by decide +kernel
private theorem deg21 : degree B21 0 = 4 := by decide +kernel
private theorem score21 : evalOrbitTaggedGroups orbitGroups B21 tag21 = -336867198035925909267792 := by decide +kernel

theorem checked21 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 21))) < 0 := by
  change evalPreparedRows rows (matrix 9 1749160011) < 0
  have eq : B21 = matrix 9 1749160011 := paddedMatrix_eq pad21
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B21 tag21 deg21 modelsChecked tagOK21, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B21 tag21 tagOK21, score21]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B22 : AdjMatrix 9 := paddedMatrix 9 29000876326889904800286
private def tag22 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36066, [0, 8, 4, 5, 1, 2, 3]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad22 : checkPaddedMatrix 9 1762148427 29000876326889904800286 = true := by decide +kernel
private theorem tagOK22 : checkTags B22 models tag22 = true := by decide +kernel
private theorem deg22 : degree B22 0 = 4 := by decide +kernel
private theorem score22 : evalOrbitTaggedGroups orbitGroups B22 tag22 = -336858398003943000265536 := by decide +kernel

theorem checked22 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 22))) < 0 := by
  change evalPreparedRows rows (matrix 9 1762148427) < 0
  have eq : B22 = matrix 9 1762148427 := paddedMatrix_eq pad22
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B22 tag22 deg22 modelsChecked tagOK22, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B22 tag22 tagOK22, score22]
  decide +kernel

private def B23 : AdjMatrix 9 := paddedMatrix 9 29001454544661789426206
private def tag23 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 4, 2, 3]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34028, [0, 6, 7, 3, 4, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad23 : checkPaddedMatrix 9 1763182667 29001454544661789426206 = true := by decide +kernel
private theorem tagOK23 : checkTags B23 models tag23 = true := by decide +kernel
private theorem deg23 : degree B23 0 = 4 := by decide +kernel
private theorem score23 : evalOrbitTaggedGroups orbitGroups B23 tag23 = -336854120852665839362400 := by decide +kernel

theorem checked23 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 23))) < 0 := by
  change evalPreparedRows rows (matrix 9 1763182667) < 0
  have eq : B23 = matrix 9 1763182667 := paddedMatrix_eq pad23
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B23 tag23 deg23 modelsChecked tagOK23, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B23 tag23 tagOK23, score23]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B24 : AdjMatrix 9 := paddedMatrix 9 29074518697605891244574
private def tag24 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 3, 2, 4, 6]), (4171, [0, 1, 4, 2, 3, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 6, 5, 2, 4]), (33955, [0, 1, 4, 7, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (34028, [0, 7, 6, 3, 4, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad24 : checkPaddedMatrix 9 1778649163 29074518697605891244574 = true := by decide +kernel
private theorem tagOK24 : checkTags B24 models tag24 = true := by decide +kernel
private theorem deg24 : degree B24 0 = 4 := by decide +kernel
private theorem score24 : evalOrbitTaggedGroups orbitGroups B24 tag24 = -336865578979852535588208 := by decide +kernel

theorem checked24 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 24))) < 0 := by
  change evalPreparedRows rows (matrix 9 1778649163) < 0
  have eq : B24 = matrix 9 1778649163 := paddedMatrix_eq pad24
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B24 tag24 deg24 modelsChecked tagOK24, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B24 tag24 tagOK24, score24]
  decide +kernel

private def B25 : AdjMatrix 9 := paddedMatrix 9 29093616211825772675614
private def tag25 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (33965, [0, 1, 7, 4, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (101740, [0, 6, 7, 1, 4, 2, 3]), (36216, [0, 6, 8, 2, 1, 3, 4]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad25 : checkPaddedMatrix 9 1784023115 29093616211825772675614 = true := by decide +kernel
private theorem tagOK25 : checkTags B25 models tag25 = true := by decide +kernel
private theorem deg25 : degree B25 0 = 4 := by decide +kernel
private theorem score25 : evalOrbitTaggedGroups orbitGroups B25 tag25 = -9418629371986393857011376 := by decide +kernel

theorem checked25 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 25))) < 0 := by
  change evalPreparedRows rows (matrix 9 1784023115) < 0
  have eq : B25 = matrix 9 1784023115 := paddedMatrix_eq pad25
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B25 tag25 deg25 modelsChecked tagOK25, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B25 tag25 tagOK25, score25]
  decide +kernel

end DegreeFourStarNinetyTwo
