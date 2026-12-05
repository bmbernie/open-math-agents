import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, some (304, 0x103276548)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (367, 0x124387560), some (367, 0x24387561), none, none, none, none, none, none, none],
  #[some (333, 0x123456780), some (333, 0x23456781), none, none, none, none, none, none, none],
  #[some (329, 0x123456870), some (329, 0x23456871), none, none, none, none, none, none, none],
  #[some (362, 0x143287650), some (362, 0x43287651), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (268, 0x214378560), none, none, none, none, none, none, none, none],
  #[some (369, 0x124387560), some (369, 0x24387561), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (603, 0x861054327), none],
  #[none, none, none, none, none, none, none, some (605, 0x861052437), none],
  #[none, none, none, none, none, none, none, some (539, 0x861054327), none],
  #[none, none, none, none, none, none, none, some (618, 0x861054327), none],
  #[none, none, none, none, none, some (515, 0x643278105), some (525, 0x543728106), some (525, 0x810625437), some (515, 0x710265438)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (21, 0x610754328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (436, 0x753264108)],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1148 = true := by
  decide +kernel

theorem window41 (i : Fin masks9.maskArray.size)
    (hi : 1148 ≤ i.val ∧ i.val < 1176) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
