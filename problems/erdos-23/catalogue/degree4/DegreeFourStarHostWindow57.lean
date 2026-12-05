import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, some (222, 0x765410328)],
  #[none, none, none, none, none, none, none, none, some (163, 0x765043218)],
  #[none, none, none, none, none, none, none, none, some (555, 0x761054328)],
  #[none, none, none, none, none, none, none, none, some (257, 0x321076548)],
  #[none, none, none, none, none, none, none, some (511, 0x865401327), some (526, 0x765043218)],
  #[none, none, none, none, none, none, none, some (199, 0x684513207), some (596, 0x761045328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (189, 0x674513208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (169, 0x765034128)],
  #[none, none, none, none, none, none, none, none, some (179, 0x647153208)],
  #[none, none, none, none, none, none, none, none, some (484, 0x760154328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (187, 0x674513208)],
  #[none, none, none, none, none, none, none, some (405, 0x865041327), some (405, 0x765041328)],
  #[none, none, none, none, none, none, none, some (535, 0x860513247), some (535, 0x760153248)],
  #[none, none, none, none, none, none, some (426, 0x875410326), some (604, 0x861054327), some (426, 0x675410328)],
  #[none, none, none, none, none, none, some (542, 0x875403216), some (542, 0x860153247), some (548, 0x760541328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (248, 0x765432108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (38, 0x675041328)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1596 = true := by
  decide +kernel

theorem window57 (i : Fin masks9.maskArray.size)
    (hi : 1596 ≤ i.val ∧ i.val < 1624) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
