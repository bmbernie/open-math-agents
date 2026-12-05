import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, some (85, 0x234057681), none, none, none, none, none, none, some (269, 0x765041328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (24, 0x67132458)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (156, 0x675401328)],
  #[none, none, none, none, none, none, none, none, some (224, 0x760541328)],
  #[none, none, none, none, none, none, none, some (513, 0x860514327), some (522, 0x760154328)],
  #[none, none, none, none, none, none, none, some (558, 0x68132457), some (197, 0x675401328)],
  #[none, none, none, none, none, none, some (541, 0x875401326), some (541, 0x860154327), some (549, 0x760541328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (245, 0x576410328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (646, 0x856401327), some (646, 0x706154328)],
  #[none, none, none, none, none, none, none, some (557, 0x568432107), some (557, 0x67132458)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (253, 0x657421308)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (3, 0x650743218)],
  #[none, none, none, none, none, none, none, some (360, 0x865421307), some (360, 0x765421308)],
  #[none, some (364, 0x234087651), some (364, 0x134087652), none, none, none, none, some (500, 0x865402137), some (500, 0x765042138)],
  #[none, none, none, none, none, none, none, some (581, 0x658421307), some (581, 0x217465308)],
  #[none, none, none, none, none, none, none, some (560, 0x658403217), some (560, 0x217043658)],
  #[none, none, none, none, none, none, none, some (336, 0x865432107), some (336, 0x765432108)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1708 = true := by
  decide +kernel

theorem window61 (i : Fin masks9.maskArray.size)
    (hi : 1708 ≤ i.val ∧ i.val < 1736) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
