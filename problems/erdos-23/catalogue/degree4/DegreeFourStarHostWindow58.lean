import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (207, 0x71652348)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (128, 0x765413208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (447, 0x765041328)],
  #[none, none, none, none, none, none, none, none, some (638, 0x71652348)],
  #[none, none, none, none, none, none, none, some (60, 0x658431207), some (648, 0x706152438)],
  #[none, none, none, none, none, none, none, some (483, 0x564830217), some (483, 0x102736458)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (213, 0x657420138)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (477, 0x706152348)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (48, 0x657431208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (130, 0x760513248)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (510, 0x860513247), some (510, 0x706153428)],
  #[none, none, none, none, none, none, none, none, some (235, 0x675423108)],
  #[none, none, none, none, none, none, none, none, some (573, 0x701625348)],
  #[some (519, 0x123745680), some (516, 0x23478561), none, none, none, none, none, none, some (86, 0x657432108)],
  #[none, some (181, 0x240356781), none, none, none, none, none, none, some (159, 0x765034128)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1624 = true := by
  decide +kernel

theorem window58 (i : Fin masks9.maskArray.size)
    (hi : 1624 ≤ i.val ∧ i.val < 1652) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
