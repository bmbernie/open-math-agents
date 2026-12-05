import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, some (566, 0x760152438)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (564, 0x761052438)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (288, 0x213487650), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (601, 0x761053428)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (275, 0x321487560), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (520, 0x761054328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (137, 0x132465870), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (597, 0x861054327), none],
  #[none, none, none, none, none, none, none, some (532, 0x860154327), none],
  #[none, none, none, none, none, none, none, some (616, 0x861054327), none],
  #[some (370, 0x132476580), some (370, 0x32476581), none, none, none, none, none, none, none],
  #[some (376, 0x124387650), some (376, 0x24387651), none, none, none, none, none, none, none],
  #[some (353, 0x132465870), some (353, 0x32465871), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1260 = true := by
  decide +kernel

theorem window45 (i : Fin masks9.maskArray.size)
    (hi : 1260 ≤ i.val ∧ i.val < 1288) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
