import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (27, 0x760152438)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (244, 0x72165438)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (47, 0x654370218)],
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
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (465, 0x706125438)],
  #[none, none, none, none, none, none, none, none, some (147, 0x752064318)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (453, 0x702156438)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (99, 0x143267580), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (599, 0x761052438)],
  #[none, none, none, none, none, none, none, none, some (518, 0x752064318)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1092 = true := by
  decide +kernel

theorem window39 (i : Fin masks9.maskArray.size)
    (hi : 1092 ≤ i.val ∧ i.val < 1120) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
