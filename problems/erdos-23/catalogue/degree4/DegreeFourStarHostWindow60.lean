import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (52, 0x607143258)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (15, 0x13276548)],
  #[none, none, none, none, none, none, none, some (61, 0x658413207), some (61, 0x607143258)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (53, 0x657413208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (124, 0x760534128)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (501, 0x865043217), some (492, 0x765401328)],
  #[none, none, none, none, none, none, none, some (324, 0x860541327), some (324, 0x760541328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (455, 0x654710328)],
  #[none, none, none, none, none, none, none, none, some (642, 0x760541328)],
  #[none, none, none, none, none, none, none, some (264, 0x320568417), some (123, 0x641503278)],
  #[none, none, none, none, none, none, none, none, some (298, 0x765432108)],
  #[none, some (233, 0x320485761), none, none, none, none, none, none, some (233, 0x760514328)],
  #[none, none, none, none, none, none, none, none, some (25, 0x76132458)],
  #[none, none, none, none, none, none, none, none, some (110, 0x132047658)],
  #[none, none, none, none, none, none, none, some (373, 0x865432107), some (373, 0x765432108)],
  #[none, some (88, 0x230457681), none, none, none, none, none, none, some (153, 0x675403218)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1680 = true := by
  decide +kernel

theorem window60 (i : Fin masks9.maskArray.size)
    (hi : 1680 ≤ i.val ∧ i.val < 1708) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
