import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, some (647, 0x865401237), some (647, 0x705261438)],
  #[none, none, none, none, none, none, none, some (459, 0x654831207), some (459, 0x12735468)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (7, 0x657431208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (476, 0x765401328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (185, 0x706534218)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (19, 0x614735208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (462, 0x706135428)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (450, 0x765401328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (186, 0x706514238)],
  #[none, none, none, none, none, none, none, some (422, 0x806542137), some (422, 0x706542138)],
  #[none, none, none, none, none, none, none, some (534, 0x806514237), some (534, 0x706154238)],
  #[none, none, none, none, none, none, none, none, some (286, 0x765410328)],
  #[none, some (39, 0x320457681), none, none, none, none, none, none, some (574, 0x760514328)],
  #[none, none, none, none, none, none, none, none, some (654, 0x710654328)],
  #[none, none, none, none, none, none, none, some (200, 0x685431027), some (602, 0x761054328)],
  #[none, none, none, none, none, none, some (514, 0x754381026), some (524, 0x654831027), some (575, 0x107263548)],
  #[none, some (149, 0x203457861), none, none, none, none, none, none, some (149, 0x675430128)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1512 = true := by
  decide +kernel

theorem window54 (i : Fin masks9.maskArray.size)
    (hi : 1512 ≤ i.val ∧ i.val < 1540) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
