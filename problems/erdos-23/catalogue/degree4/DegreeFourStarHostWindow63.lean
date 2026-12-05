import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, some (452, 0x560734218)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (44, 0x426130857), some (44, 0x35124768)],
  #[none, none, none, none, none, none, none, none, some (238, 0x765403128)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (283, 0x765430218)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (58, 0x576032148)],
  #[none, none, none, none, none, none, none, none, some (76, 0x32154768)],
  #[none, some (132, 0x230465871), none, none, none, none, none, none, some (132, 0x657423108)],
  #[none, none, none, none, none, none, none, some (173, 0x503641827), some (625, 0x614275038)],
  #[none, some (152, 0x302457681), none, none, none, none, none, none, some (152, 0x675420318)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (133, 0x657423108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (134, 0x765430218)],
  #[none, some (328, 0x234078561), some (328, 0x134078562), none, none, none, none, none, some (84, 0x657043218)],
  #[none, none, none, none, none, none, none, none, some (300, 0x210356748)],
  #[none, none, none, none, none, none, none, none, some (237, 0x675430128)],
  #[none, none, none, none, none, none, none, none, some (103, 0x123045678)],
  #[none, none, none, none, none, none, none, none, some (226, 0x765430218)],
  #[none, none, none, none, none, none, none, some (374, 0x865432107), some (374, 0x765432108)],
  #[none, some (372, 0x234087561), some (372, 0x134087562), none, none, none, none, some (241, 0x685430217), some (241, 0x675034218)],
  #[none, none, none, none, none, none, none, none, some (556, 0x576034218)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1764 = true := by
  decide +kernel

theorem window63 (i : Fin masks9.maskArray.size)
    (hi : 1764 ≤ i.val ∧ i.val < 1792) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
