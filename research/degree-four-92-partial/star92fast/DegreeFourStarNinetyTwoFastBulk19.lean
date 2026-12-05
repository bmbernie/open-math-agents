import DegreeFourStarNinetyTwoFastData

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B38 : AdjMatrix 9 := paddedMatrix 9 56724677102049299874334
private def tag38 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 2, 3, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (33965, [0, 1, 7, 2, 5, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 1, 4, 3]), (36216, [0, 6, 8, 2, 3, 4, 1]), (36216, [0, 8, 7, 2, 1, 3, 4])]
  | _ => []

private theorem pad38 : checkPaddedMatrix 9 3235514443 56724677102049299874334 = true := by decide +kernel
private theorem tagOK38 : checkTags B38 models tag38 = true := by decide +kernel
private theorem deg38 : degree B38 0 = 4 := by decide +kernel
private theorem score38 : evalOrbitTaggedGroups orbitGroups B38 tag38 = -336864332816682876942336 := by decide +kernel

theorem checked38 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 38))) < 0 := by
  change evalPreparedRows rows (matrix 9 3235514443) < 0
  have eq : B38 = matrix 9 3235514443 := paddedMatrix_eq pad38
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B38 tag38 deg38 modelsChecked tagOK38, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B38 tag38 tagOK38, score38]
  decide +kernel

private def B39 : AdjMatrix 9 := paddedMatrix 9 56760739671684568957470
private def tag39 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 1, 2, 3, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33965, [0, 1, 6, 2, 5, 3, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 1, 2, 3, 4]), (36216, [0, 8, 6, 2, 1, 3, 4]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad39 : checkPaddedMatrix 9 3242395723 56760739671684568957470 = true := by decide +kernel
private theorem tagOK39 : checkTags B39 models tag39 = true := by decide +kernel
private theorem deg39 : degree B39 0 = 4 := by decide +kernel
private theorem score39 : evalOrbitTaggedGroups orbitGroups B39 tag39 = -336858016013064509342832 := by decide +kernel

theorem checked39 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 39))) < 0 := by
  change evalPreparedRows rows (matrix 9 3242395723) < 0
  have eq : B39 = matrix 9 3242395723 := paddedMatrix_eq pad39
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B39 tag39 deg39 modelsChecked tagOK39, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B39 tag39 tagOK39, score39]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B40 : AdjMatrix 9 := paddedMatrix 9 56760811729287180042782
private def tag40 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 1, 3, 2, 4]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33965, [0, 1, 6, 3, 5, 2, 4]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 1, 3, 6, 7, 2, 4]), (36216, [0, 8, 6, 3, 1, 2, 4]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad40 : checkPaddedMatrix 9 3242526795 56760811729287180042782 = true := by decide +kernel
private theorem tagOK40 : checkTags B40 models tag40 = true := by decide +kernel
private theorem deg40 : degree B40 0 = 4 := by decide +kernel
private theorem score40 : evalOrbitTaggedGroups orbitGroups B40 tag40 = -336860658692467892203104 := by decide +kernel

theorem checked40 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 40))) < 0 := by
  change evalPreparedRows rows (matrix 9 3242526795) < 0
  have eq : B40 = matrix 9 3242526795 := paddedMatrix_eq pad40
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B40 tag40 deg40 modelsChecked tagOK40, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B40 tag40 tagOK40, score40]
  decide +kernel

private def B41 : AdjMatrix 9 := paddedMatrix 9 56760920314847925961246
private def tag41 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 1, 3, 2]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36066, [0, 7, 4, 6, 1, 3, 2]), (36066, [0, 8, 4, 6, 2, 3, 1]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad41 : checkPaddedMatrix 9 3242737739 56760920314847925961246 = true := by decide +kernel
private theorem tagOK41 : checkTags B41 models tag41 = true := by decide +kernel
private theorem deg41 : degree B41 0 = 4 := by decide +kernel
private theorem score41 : evalOrbitTaggedGroups orbitGroups B41 tag41 = -27414424772038152305002944 := by decide +kernel

theorem checked41 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 41))) < 0 := by
  change evalPreparedRows rows (matrix 9 3242737739) < 0
  have eq : B41 = matrix 9 3242737739 := paddedMatrix_eq pad41
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B41 tag41 deg41 modelsChecked tagOK41, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B41 tag41 tagOK41, score41]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B42 : AdjMatrix 9 := paddedMatrix 9 56779367058921669001758
private def tag42 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 1, 4, 2, 3, 5]), (4171, [0, 1, 4, 2, 3, 6]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(33877, [0, 4, 5, 6, 1, 2, 3]), (36066, [0, 7, 4, 5, 2, 3, 1]), (36066, [0, 8, 4, 5, 2, 3, 1]), (36066, [0, 7, 4, 6, 2, 3, 1]), (36066, [0, 8, 4, 6, 2, 3, 1]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad42 : checkPaddedMatrix 9 3246932043 56779367058921669001758 = true := by decide +kernel
private theorem tagOK42 : checkTags B42 models tag42 = true := by decide +kernel
private theorem deg42 : degree B42 0 = 4 := by decide +kernel
private theorem score42 : evalOrbitTaggedGroups orbitGroups B42 tag42 = -21816327755877916412699712 := by decide +kernel

theorem checked42 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 42))) < 0 := by
  change evalPreparedRows rows (matrix 9 3246932043) < 0
  have eq : B42 = matrix 9 3246932043 := paddedMatrix_eq pad42
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B42 tag42 deg42 modelsChecked tagOK42, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B42 tag42 tagOK42, score42]
  decide +kernel

private def B43 : AdjMatrix 9 := paddedMatrix 9 56779873214710075900446
private def tag43 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (34227, [0, 2, 3, 6, 8, 1, 4]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad43 : checkPaddedMatrix 9 3247835211 56779873214710075900446 = true := by decide +kernel
private theorem tagOK43 : checkTags B43 models tag43 = true := by decide +kernel
private theorem deg43 : degree B43 0 = 4 := by decide +kernel
private theorem score43 : evalOrbitTaggedGroups orbitGroups B43 tag43 = -2062948131316485797834448 := by decide +kernel

theorem checked43 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 43))) < 0 := by
  change evalPreparedRows rows (matrix 9 3247835211) < 0
  have eq : B43 = matrix 9 3247835211 := paddedMatrix_eq pad43
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B43 tag43 deg43 modelsChecked tagOK43, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B43 tag43 tagOK43, score43]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B44 : AdjMatrix 9 := paddedMatrix 9 56853660199783827259934
private def tag44 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 4, 1, 3]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36066, [0, 7, 1, 5, 2, 4, 3]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 2, 3, 4, 1]), (34227, [0, 2, 3, 6, 8, 1, 4]), (36216, [0, 7, 8, 2, 3, 4, 1])]
  | _ => []

private theorem pad44 : checkPaddedMatrix 9 3264612427 56853660199783827259934 = true := by decide +kernel
private theorem tagOK44 : checkTags B44 models tag44 = true := by decide +kernel
private theorem deg44 : degree B44 0 = 4 := by decide +kernel
private theorem score44 : evalOrbitTaggedGroups orbitGroups B44 tag44 = -336870131455407745833840 := by decide +kernel

theorem checked44 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 44))) < 0 := by
  change evalPreparedRows rows (matrix 9 3264612427) < 0
  have eq : B44 = matrix 9 3264612427 := paddedMatrix_eq pad44
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B44 tag44 deg44 modelsChecked tagOK44, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B44 tag44 tagOK44, score44]
  decide +kernel

private def B45 : AdjMatrix 9 := paddedMatrix 9 57075025623489056096798
private def tag45 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 3, 1, 4]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 3, 4]), (36076, [0, 7, 5, 1, 2, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 2, 3, 6, 7, 1, 4]), (34227, [0, 2, 3, 6, 8, 1, 4]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad45 : checkPaddedMatrix 9 3314944075 57075025623489056096798 = true := by decide +kernel
private theorem tagOK45 : checkTags B45 models tag45 = true := by decide +kernel
private theorem deg45 : degree B45 0 = 4 := by decide +kernel
private theorem score45 : evalOrbitTaggedGroups orbitGroups B45 tag45 = -336849498043947842323968 := by decide +kernel

theorem checked45 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 45))) < 0 := by
  change evalPreparedRows rows (matrix 9 3314944075) < 0
  have eq : B45 = matrix 9 3314944075 := paddedMatrix_eq pad45
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B45 tag45 deg45 modelsChecked tagOK45, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B45 tag45 tagOK45, score45]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B46 : AdjMatrix 9 := paddedMatrix 9 57075169743066588529182
private def tag46 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 2, 3, 1, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 2, 3, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 6, 7, 2, 3, 4, 1]), (36216, [0, 6, 8, 2, 3, 4, 1]), (34227, [0, 2, 3, 7, 8, 1, 4])]
  | _ => []

private theorem pad46 : checkPaddedMatrix 9 3315206219 57075169743066588529182 = true := by decide +kernel
private theorem tagOK46 : checkTags B46 models tag46 = true := by decide +kernel
private theorem deg46 : degree B46 0 = 4 := by decide +kernel
private theorem score46 : evalOrbitTaggedGroups orbitGroups B46 tag46 = -336866186804138448608448 := by decide +kernel

theorem checked46 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 46))) < 0 := by
  change evalPreparedRows rows (matrix 9 3315206219) < 0
  have eq : B46 = matrix 9 3315206219 := paddedMatrix_eq pad46
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B46 tag46 deg46 modelsChecked tagOK46, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B46 tag46 tagOK46, score46]
  decide +kernel

private def B47 : AdjMatrix 9 := paddedMatrix 9 57185850216304905306654
private def tag47 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36066, [0, 8, 1, 5, 2, 3, 4]), (36216, [0, 7, 6, 4, 2, 3, 1]), (36216, [0, 6, 8, 2, 3, 4, 1]), (36216, [0, 7, 8, 3, 2, 4, 1])]
  | _ => []

private theorem pad47 : checkPaddedMatrix 9 3340372043 57185850216304905306654 = true := by decide +kernel
private theorem tagOK47 : checkTags B47 models tag47 = true := by decide +kernel
private theorem deg47 : degree B47 0 = 4 := by decide +kernel
private theorem score47 : evalOrbitTaggedGroups orbitGroups B47 tag47 = -336861695412074843256384 := by decide +kernel

theorem checked47 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 47))) < 0 := by
  change evalPreparedRows rows (matrix 9 3340372043) < 0
  have eq : B47 = matrix 9 3340372043 := paddedMatrix_eq pad47
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B47 tag47 deg47 modelsChecked tagOK47, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B47 tag47 tagOK47, score47]
  decide +kernel

end DegreeFourStarNinetyTwo

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def B48 : AdjMatrix 9 := paddedMatrix 9 57185922273907516391966
private def tag48 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 3, 4, 1, 2]), (1118, [0, 7, 3, 4, 1, 2]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 3, 4, 2]), (36076, [0, 7, 5, 1, 3, 4, 2]), (36066, [0, 8, 1, 5, 2, 3, 4]), (34227, [0, 3, 4, 6, 7, 1, 2]), (36216, [0, 6, 8, 3, 2, 4, 1]), (36216, [0, 7, 8, 3, 2, 4, 1])]
  | _ => []

private theorem pad48 : checkPaddedMatrix 9 3340503115 57185922273907516391966 = true := by decide +kernel
private theorem tagOK48 : checkTags B48 models tag48 = true := by decide +kernel
private theorem deg48 : degree B48 0 = 4 := by decide +kernel
private theorem score48 : evalOrbitTaggedGroups orbitGroups B48 tag48 = -336864529117240348425840 := by decide +kernel

theorem checked48 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 48))) < 0 := by
  change evalPreparedRows rows (matrix 9 3340503115) < 0
  have eq : B48 = matrix 9 3340503115 := paddedMatrix_eq pad48
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B48 tag48 deg48 modelsChecked tagOK48, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B48 tag48 tagOK48, score48]
  decide +kernel

private def B49 : AdjMatrix 9 := paddedMatrix 9 57354172243581784637982
private def tag49 : ℕ → List (Erd23Core.RootTag 9)
  | 4 => [(75, [0, 1, 2, 3, 4])]
  | 5 => [(4171, [0, 2, 1, 3, 4, 5]), (1118, [0, 6, 2, 4, 1, 3]), (1118, [0, 7, 1, 3, 2, 4]), (1118, [0, 8, 2, 3, 1, 4])]
  | 6 => [(36076, [0, 6, 5, 1, 2, 4, 3]), (33965, [0, 1, 7, 3, 5, 2, 4]), (36066, [0, 8, 1, 5, 2, 3, 4]), (101740, [0, 6, 7, 1, 3, 2, 4]), (36216, [0, 6, 8, 2, 3, 4, 1]), (36216, [0, 8, 7, 3, 1, 2, 4])]
  | _ => []

private theorem pad49 : checkPaddedMatrix 9 3378120779 57354172243581784637982 = true := by decide +kernel
private theorem tagOK49 : checkTags B49 models tag49 = true := by decide +kernel
private theorem deg49 : degree B49 0 = 4 := by decide +kernel
private theorem score49 : evalOrbitTaggedGroups orbitGroups B49 tag49 = -336848509810972864276704 := by decide +kernel

theorem checked49 : evalPreparedRows rows (matrix 9 (degreeFourStars9.word (hostIndex 49))) < 0 := by
  change evalPreparedRows rows (matrix 9 3378120779) < 0
  have eq : B49 = matrix 9 3378120779 := paddedMatrix_eq pad49
  unfold rows
  rw [← eq, ← evalTaggedGroups_eq groups B49 tag49 deg49 modelsChecked tagOK49, ← orbitGroups_bases, ← evalOrbitTaggedGroups_eq orbitGroups B49 tag49 tagOK49, score49]
  decide +kernel

end DegreeFourStarNinetyTwo
