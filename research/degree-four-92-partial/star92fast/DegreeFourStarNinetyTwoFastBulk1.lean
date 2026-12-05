import DegreeFourStarNinetyTwoFastData

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B2 : AdjMatrix 9 := paddedMatrix 9 28389827645761424654878
private def tag2 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 3, 2, 4, 5]), (4171, [0, 1, 4, 2, 3, 6]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 3, 4, 6, 5, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36066, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad2 : checkPaddedMatrix 9 1623728203 28389827645761424654878 = true := by decide +kernel
private theorem tagOK2 : checkTags B2 models tag2 = true := by decide +kernel
private theorem deg2 : degree B2 0 = 4 := by decide +kernel
private theorem score2 : evalOrbitTaggedGroups orbitGroups B2 tag2 = -86565245754483907399290240 := by decide +kernel

theorem checked2 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 2))) < 0 := by
  change evalPreparedRows rows (matrix 9 1623728203) < 0
  have eq : B2 = matrix 9 1623728203 := paddedMatrix_eq pad2
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B2 tag2 deg2 modelsChecked tagOK2, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B2 tag2 tagOK2, score2]
  decide +kernel

private def B3 : AdjMatrix 9 := paddedMatrix 9 28390406358313541763614
private def tag3 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 3, 2, 4, 5]), (4171, [0, 1, 4, 2, 3, 6]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 3, 4, 1, 2]), (36066, [0, 7, 3, 5, 1, 2, 4]), (36066, [0, 8, 3, 5, 1, 2, 4]), (36066, [0, 7, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (34227, [0, 1, 2, 7, 8, 3, 4])]
  | _ => []

private theorem pad3 : checkPaddedMatrix 9 1624776779 28390406358313541763614 = true := by decide +kernel
private theorem tagOK3 : checkTags B3 models tag3 = true := by decide +kernel
private theorem deg3 : degree B3 0 = 4 := by decide +kernel
private theorem score3 : evalOrbitTaggedGroups orbitGroups B3 tag3 = -336870262958977389282624 := by decide +kernel

theorem checked3 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 3))) < 0 := by
  change evalPreparedRows rows (matrix 9 1624776779) < 0
  have eq : B3 = matrix 9 1624776779 := paddedMatrix_eq pad3
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B3 tag3 deg3 modelsChecked tagOK3, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B3 tag3 tagOK3, score3]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B4 : AdjMatrix 9 := paddedMatrix 9 28408058001561609454110
private def tag4 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 2, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 2, 6, 5, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad4 : checkPaddedMatrix 9 1627523147 28408058001561609454110 = true := by decide +kernel
private theorem tagOK4 : checkTags B4 models tag4 = true := by decide +kernel
private theorem deg4 : degree B4 0 = 4 := by decide +kernel
private theorem score4 : evalOrbitTaggedGroups orbitGroups B4 tag4 = -336864440941101802397088 := by decide +kernel

theorem checked4 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 4))) < 0 := by
  change evalPreparedRows rows (matrix 9 1627523147) < 0
  have eq : B4 = matrix 9 1627523147 := paddedMatrix_eq pad4
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B4 tag4 deg4 modelsChecked tagOK4, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B4 tag4 tagOK4, score4]
  decide +kernel

private def B5 : AdjMatrix 9 := paddedMatrix 9 28408058071930362003998
private def tag5 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 2, 3, 4, 5]), (4171, [0, 1, 2, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 2, 5, 6, 1, 3, 4]), (33955, [0, 2, 3, 7, 5, 1, 4]), (33965, [0, 2, 8, 1, 5, 3, 4]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad5 : checkPaddedMatrix 9 1627525195 28408058071930362003998 = true := by decide +kernel
private theorem tagOK5 : checkTags B5 models tag5 = true := by decide +kernel
private theorem deg5 : degree B5 0 = 4 := by decide +kernel
private theorem score5 : evalOrbitTaggedGroups orbitGroups B5 tag5 = -336864380797231856173152 := by decide +kernel

theorem checked5 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 5))) < 0 := by
  change evalPreparedRows rows (matrix 9 1627525195) < 0
  have eq : B5 = matrix 9 1627525195 := paddedMatrix_eq pad5
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B5 tag5 deg5 modelsChecked tagOK5, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B5 tag5 tagOK5, score5]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B6 : AdjMatrix 9 := paddedMatrix 9 28408274673521985454622
private def tag6 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33955, [0, 3, 4, 5, 7, 1, 2]), (36066, [0, 8, 4, 5, 1, 2, 3]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad6 : checkPaddedMatrix 9 1627930699 28408274673521985454622 = true := by decide +kernel
private theorem tagOK6 : checkTags B6 models tag6 = true := by decide +kernel
private theorem deg6 : degree B6 0 = 4 := by decide +kernel
private theorem score6 : evalOrbitTaggedGroups orbitGroups B6 tag6 = -336878676402139128145104 := by decide +kernel

theorem checked6 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 6))) < 0 := by
  change evalPreparedRows rows (matrix 9 1627930699) < 0
  have eq : B6 = matrix 9 1627930699 := paddedMatrix_eq pad6
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B6 tag6 deg6 modelsChecked tagOK6, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B6 tag6 tagOK6, score6]
  decide +kernel

private def B7 : AdjMatrix 9 := paddedMatrix 9 28408636714113726562846
private def tag7 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 2, 3, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 2, 3, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 2, 3, 7, 6, 1, 4]), (33965, [0, 2, 8, 1, 6, 3, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad7 : checkPaddedMatrix 9 1628571723 28408636714113726562846 = true := by decide +kernel
private theorem tagOK7 : checkTags B7 models tag7 = true := by decide +kernel
private theorem deg7 : degree B7 0 = 4 := by decide +kernel
private theorem score7 : evalOrbitTaggedGroups orbitGroups B7 tag7 = -336840160516192664670240 := by decide +kernel

theorem checked7 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 7))) < 0 := by
  change evalPreparedRows rows (matrix 9 1628571723) < 0
  have eq : B7 = matrix 9 1628571723 := paddedMatrix_eq pad7
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B7 tag7 deg7 modelsChecked tagOK7, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B7 tag7 tagOK7, score7]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B8 : AdjMatrix 9 := paddedMatrix 9 28408708771716337648158
private def tag8 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 3, 2, 4, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 3, 2, 4]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33877, [0, 3, 6, 7, 1, 2, 4]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad8 : checkPaddedMatrix 9 1628702795 28408708771716337648158 = true := by decide +kernel
private theorem tagOK8 : checkTags B8 models tag8 = true := by decide +kernel
private theorem deg8 : degree B8 0 = 4 := by decide +kernel
private theorem score8 : evalOrbitTaggedGroups orbitGroups B8 tag8 = -336855869493295724139168 := by decide +kernel

theorem checked8 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 8))) < 0 := by
  change evalPreparedRows rows (matrix 9 1628702795) < 0
  have eq : B8 = matrix 9 1628702795 := paddedMatrix_eq pad8
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B8 tag8 deg8 modelsChecked tagOK8, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B8 tag8 tagOK8, score8]
  decide +kernel

private def B9 : AdjMatrix 9 := paddedMatrix 9 28408852891293870080542
private def tag9 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 3, 2, 4, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(34028, [0, 6, 5, 1, 4, 2, 3]), (33955, [0, 1, 3, 7, 5, 2, 4]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 3, 4, 6, 7, 1, 2]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 3, 7, 1, 2, 4])]
  | _ => []

private theorem pad9 : checkPaddedMatrix 9 1628964939 28408852891293870080542 = true := by decide +kernel
private theorem tagOK9 : checkTags B9 models tag9 = true := by decide +kernel
private theorem deg9 : degree B9 0 = 4 := by decide +kernel
private theorem score9 : evalOrbitTaggedGroups orbitGroups B9 tag9 = -336856793986848377587536 := by decide +kernel

theorem checked9 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 9))) < 0 := by
  change evalPreparedRows rows (matrix 9 1628964939) < 0
  have eq : B9 = matrix 9 1628964939 := paddedMatrix_eq pad9
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B9 tag9 deg9 modelsChecked tagOK9, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B9 tag9 tagOK9, score9]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B10 : AdjMatrix 9 := paddedMatrix 9 28481917044237971898910
private def tag10 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 3, 2, 4, 6]), (4171, [0, 1, 4, 2, 3, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 3, 6, 5, 2, 4]), (33955, [0, 1, 4, 7, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33955, [0, 3, 4, 7, 6, 1, 2]), (36066, [0, 8, 3, 6, 1, 2, 4]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad10 : checkPaddedMatrix 9 1644431435 28481917044237971898910 = true := by decide +kernel
private theorem tagOK10 : checkTags B10 models tag10 = true := by decide +kernel
private theorem deg10 : degree B10 0 = 4 := by decide +kernel
private theorem score10 : evalOrbitTaggedGroups orbitGroups B10 tag10 = -336870798768575508418992 := by decide +kernel

theorem checked10 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 10))) < 0 := by
  change evalPreparedRows rows (matrix 9 1644431435) < 0
  have eq : B10 = matrix 9 1644431435 := paddedMatrix_eq pad10
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B10 tag10 deg10 modelsChecked tagOK10, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B10 tag10 tagOK10, score10]
  decide +kernel

private def B11 : AdjMatrix 9 := paddedMatrix 9 28482061163815504331294
private def tag11 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 4, 2, 3, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33955, [0, 1, 4, 6, 5, 2, 3]), (33955, [0, 1, 4, 7, 5, 2, 3]), (33965, [0, 1, 8, 2, 5, 3, 4]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad11 : checkPaddedMatrix 9 1644693579 28482061163815504331294 = true := by decide +kernel
private theorem tagOK11 : checkTags B11 models tag11 = true := by decide +kernel
private theorem deg11 : degree B11 0 = 4 := by decide +kernel
private theorem score11 : evalOrbitTaggedGroups orbitGroups B11 tag11 = -336871296600191370623088 := by decide +kernel

theorem checked11 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 11))) < 0 := by
  change evalPreparedRows rows (matrix 9 1644693579) < 0
  have eq : B11 = matrix 9 1644693579 := paddedMatrix_eq pad11
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B11 tag11 deg11 modelsChecked tagOK11, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B11 tag11 tagOK11, score11]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B12 : AdjMatrix 9 := paddedMatrix 9 28482061658595736814110
private def tag12 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (4171, [0, 1, 4, 2, 3, 7]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33877, [0, 4, 5, 7, 1, 2, 3]), (36066, [0, 8, 4, 5, 1, 2, 3]), (33877, [0, 4, 6, 7, 1, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36066, [0, 8, 4, 7, 1, 2, 3])]
  | _ => []

private theorem pad12 : checkPaddedMatrix 9 1644707915 28482061658595736814110 = true := by decide +kernel
private theorem tagOK12 : checkTags B12 models tag12 = true := by decide +kernel
private theorem deg12 : degree B12 0 = 4 := by decide +kernel
private theorem score12 : evalOrbitTaggedGroups orbitGroups B12 tag12 = -11661851179508937181373376 := by decide +kernel

theorem checked12 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 12))) < 0 := by
  change evalPreparedRows rows (matrix 9 1644707915) < 0
  have eq : B12 = matrix 9 1644707915 := paddedMatrix_eq pad12
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B12 tag12 deg12 modelsChecked tagOK12, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B12 tag12 tagOK12, score12]
  decide +kernel

private def B13 : AdjMatrix 9 := paddedMatrix 9 28500508402669446431262
private def tag13 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (1118, [0, 7, 1, 4, 2, 3]), (1118, [0, 8, 1, 2, 3, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (33965, [0, 4, 7, 1, 5, 2, 3]), (36066, [0, 8, 4, 5, 1, 2, 3]), (33965, [0, 4, 7, 1, 6, 2, 3]), (36066, [0, 8, 4, 6, 1, 2, 3]), (36216, [0, 7, 8, 1, 2, 4, 3])]
  | _ => []

private theorem pad13 : checkPaddedMatrix 9 1648902219 28500508402669446431262 = true := by decide +kernel
private theorem tagOK13 : checkTags B13 models tag13 = true := by decide +kernel
private theorem deg13 : degree B13 0 = 4 := by decide +kernel
private theorem score13 : evalOrbitTaggedGroups orbitGroups B13 tag13 = -336864453542204657349168 := by decide +kernel

theorem checked13 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 13))) < 0 := by
  change evalPreparedRows rows (matrix 9 1648902219) < 0
  have eq : B13 = matrix 9 1648902219 := paddedMatrix_eq pad13
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B13 tag13 deg13 modelsChecked tagOK13, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B13 tag13 tagOK13, score13]
  decide +kernel

end DegreeFourStarNinetyTwo
