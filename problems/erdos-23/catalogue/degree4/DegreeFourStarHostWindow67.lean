import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, some (198, 0x571048326), some (649, 0x685413207), some (198, 0x473256108)],
  #[none, none, none, none, none, none, none, none, some (580, 0x567432108)],
  #[none, none, none, none, none, none, none, none, some (223, 0x473265108)],
  #[none, none, none, none, none, none, none, none, some (285, 0x756432108)],
  #[none, none, none, none, none, none, none, none, some (279, 0x765432018)],
  #[none, none, none, none, none, none, none, some (377, 0x865432107), some (377, 0x765432108)],
  #[some (412, 0x123548760), some (412, 0x23548761), some (553, 0x103476852), none, none, none, none, none, some (314, 0x764521038)],
  #[some (318, 0x123564870), none, some (318, 0x301475862), none, none, none, none, none, some (295, 0x765402318)],
  #[some (417, 0x123568740), some (417, 0x23568741), some (178, 0x310468752), none, none, none, none, some (340, 0x864532107), some (340, 0x764532108)],
  #[some (418, 0x132587640), some (418, 0x32587641), some (418, 0x310487652), some (418, 0x210487653), none, none, some (402, 0x875413206), some (402, 0x865413207), some (402, 0x765413208)],
  #[none, none, none, none, none, none, none, none, some (290, 0x765432108)],
  #[none, none, none, none, none, none, some (499, 0x754308216), some (499, 0x654038217), some (296, 0x213076548)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some (22, 0x543710826), none, some (630, 0x721064358)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (142, 0x721065438)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some (160, 0x534712086), none, some (154, 0x21743568)],
  #[none, none, none, none, none, none, none, none, some (136, 0x702164538)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1876 = true := by
  decide +kernel

theorem window67 (i : Fin masks9.maskArray.size)
    (hi : 1876 ≤ i.val ∧ i.val < 1897) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
