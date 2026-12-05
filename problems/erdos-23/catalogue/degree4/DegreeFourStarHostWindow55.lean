import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, some (461, 0x647135208)],
  #[none, none, none, none, none, none, some (489, 0x753402186), some (489, 0x653042187), some (112, 0x124037658)],
  #[none, some (43, 0x230456871), none, none, none, none, none, none, some (172, 0x675430128)],
  #[none, none, none, none, none, none, none, none, some (469, 0x674153208)],
  #[none, none, none, none, none, none, some (481, 0x453718206), none, some (562, 0x701253468)],
  #[none, none, none, none, none, none, none, some (600, 0x865041327), some (600, 0x764150328)],
  #[none, none, none, none, none, none, none, some (537, 0x860513247), some (531, 0x706153248)],
  #[none, none, none, none, none, none, some (30, 0x547302186), some (665, 0x865041327), some (30, 0x17253468)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (191, 0x675431028)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (544, 0x760541238)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (161, 0x654731028)],
  #[none, none, none, none, none, none, none, none, some (572, 0x765041328)],
  #[none, none, none, none, none, none, none, some (425, 0x861054237), some (425, 0x761054238)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (119, 0x765431028)],
  #[none, none, none, none, none, none, none, none, some (470, 0x765041328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (20, 0x610754328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (216, 0x546382107), some (216, 0x106273548)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1540 = true := by
  decide +kernel

theorem window55 (i : Fin masks9.maskArray.size)
    (hi : 1540 ≤ i.val ∧ i.val < 1568) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
