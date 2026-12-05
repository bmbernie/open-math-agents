import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[some (273, 0x314286570), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (303, 0x213457860), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (309, 0x432187650), none, none, none, none, none, none, none, none],
  #[some (366, 0x123457680), some (366, 0x23457681), none, none, none, none, none, none, none],
  #[some (380, 0x143276850), some (380, 0x43276851), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (308, 0x432187650), none, none, none, none, none, none, none, none],
  #[some (371, 0x124387650), some (371, 0x24387651), none, none, none, none, none, none, none],
  #[some (396, 0x214387650), some (396, 0x204387651), some (396, 0x104387652), none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (397, 0x321476580), some (397, 0x320476581), some (397, 0x310476582), some (397, 0x210476583), none, none, none, none, none],
  #[some (390, 0x213476580), some (390, 0x203476581), some (390, 0x103476582), none, none, none, none, none, none],
  #[some (398, 0x321465870), some (398, 0x320465871), some (398, 0x310465872), some (398, 0x210465873), none, none, none, none, none],
  #[some (378, 0x143287650), some (378, 0x43287651), none, none, none, none, none, none, none],
  #[some (395, 0x214387650), some (395, 0x204387651), some (395, 0x104387652), none, none, none, none, none, none],
  #[some (399, 0x321458760), some (399, 0x320458761), some (399, 0x310458762), some (399, 0x210458763), none, none, none, none, none],
  #[some (400, 0x432187650), some (400, 0x432087651), some (400, 0x431087652), some (400, 0x421087653), some (400, 0x321087654), none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (91, 0x765432108)],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1400 = true := by
  decide +kernel

theorem window50 (i : Fin masks9.maskArray.size)
    (hi : 1400 ≤ i.val ∧ i.val < 1428) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
