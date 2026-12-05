import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, some (323, 0x230456781), some (323, 0x130456782), none, none, none, none, some (174, 0x685430217), some (494, 0x756043218)],
  #[none, some (408, 0x203478561), some (408, 0x103478562), none, none, none, none, none, some (113, 0x657432108)],
  #[none, none, none, none, none, none, some (182, 0x574308216), none, some (23, 0x21753648)],
  #[none, none, none, none, none, none, some (502, 0x753408216), some (502, 0x653048217), some (315, 0x214076538)],
  #[none, some (331, 0x234058761), some (331, 0x134058762), none, none, none, none, some (331, 0x856032147), some (331, 0x756032148)],
  #[none, none, none, none, none, none, none, none, some (72, 0x756430218)],
  #[none, some (131, 0x234067851), none, none, none, none, none, none, some (54, 0x567032148)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (250, 0x765432108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (140, 0x765413208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (252, 0x657013248)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (55, 0x132076548)],
  #[none, none, none, none, none, none, none, none, some (106, 0x765401328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (62, 0x657421308)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1736 = true := by
  decide +kernel

theorem window62 (i : Fin masks9.maskArray.size)
    (hi : 1736 ≤ i.val ∧ i.val < 1764) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
