import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, some (582, 0x865410327), some (582, 0x761054328)],
  #[none, none, none, none, none, none, none, some (667, 0x865421037), some (667, 0x721065438)],
  #[none, none, none, none, none, none, none, none, some (432, 0x756034218)],
  #[some (180, 0x215348760), none, none, none, none, none, none, none, some (472, 0x764150328)],
  #[none, none, none, none, none, none, none, none, some (643, 0x71625438)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (442, 0x52731468)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (71, 0x645312087), none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (206, 0x765410238)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (29, 0x706542318)],
  #[none, none, none, none, none, none, none, none, some (636, 0x170653428)],
  #[none, none, none, none, none, none, none, none, some (127, 0x764521038)],
  #[none, none, none, none, none, none, none, none, some (458, 0x765042318)],
  #[some (247, 0x325178460), none, none, none, none, none, none, none, some (474, 0x764150238)],
  #[none, none, none, none, none, none, none, none, some (662, 0x76134258)],
  #[none, none, none, none, none, none, none, none, some (637, 0x72561348)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1456 = true := by
  decide +kernel

theorem window52 (i : Fin masks9.maskArray.size)
    (hi : 1456 ≤ i.val ∧ i.val < 1484) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
