import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[some (335, 0x124368750), some (335, 0x24368751), none, none, none, none, none, none, none],
  #[some (330, 0x123467580), some (330, 0x23467581), none, none, none, none, none, none, none],
  #[some (365, 0x123475680), some (365, 0x23475681), none, none, none, none, none, none, none],
  #[none, none, none, none, none, some (406, 0x764382105), none, some (406, 0x564382107), some (56, 0x210647538)],
  #[none, none, none, none, none, none, none, none, some (227, 0x102364758)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (270, 0x321476580), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (105, 0x32147658)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (368, 0x132476580), some (368, 0x32476581), none, none, none, none, none, none, none],
  #[some (356, 0x132486570), some (356, 0x32486571), none, none, none, none, none, none, none],
  #[some (359, 0x143287650), some (359, 0x43287651), none, none, none, none, none, none, none],
  #[some (349, 0x123456870), some (349, 0x23456871), none, none, none, none, none, none, none],
  #[some (352, 0x124386750), some (352, 0x24386751), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (271, 0x132465780), none, none, none, none, none, none, none, none],
  #[some (350, 0x132465870), some (350, 0x32465871), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (385, 0x213458760), some (385, 0x203458761), some (385, 0x103458762), none, none, none, none, none, none],
  #[some (387, 0x213457680), some (387, 0x203457681), some (387, 0x103457682), none, none, none, none, none, none],
  #[some (393, 0x214387650), some (393, 0x204387651), some (393, 0x104387652), none, none, none, none, none, none],
  #[some (388, 0x213456870), some (388, 0x203456871), some (388, 0x103456872), none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (230, 0x214386750), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, some (429, 0x764380215), none, some (429, 0x564380217), some (641, 0x62175438)],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1372 = true := by
  decide +kernel

theorem window49 (i : Fin masks9.maskArray.size)
    (hi : 1372 ≤ i.val ∧ i.val < 1400) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
