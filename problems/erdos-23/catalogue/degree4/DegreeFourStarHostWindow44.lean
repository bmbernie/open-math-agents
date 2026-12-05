import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, some (460, 0x610854327), some (460, 0x532764108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (236, 0x213475860), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (466, 0x617045328)],
  #[none, none, none, none, none, none, none, none, some (102, 0x12345768)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (299, 0x321476850), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (567, 0x760153248)],
  #[none, none, none, none, none, none, some (420, 0x751480326), some (420, 0x651480327), some (50, 0x320547618)],
  #[none, none, none, none, none, none, none, none, some (107, 0x32147658)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (565, 0x761053248)],
  #[none, none, none, none, none, none, none, none, some (258, 0x321076548)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (234, 0x132476580), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (77, 0x143265870), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (468, 0x617045328)],
  #[none, none, none, none, none, none, none, some (193, 0x563248017), some (563, 0x610453278)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (96, 0x243157680), none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1232 = true := by
  decide +kernel

theorem window44 (i : Fin masks9.maskArray.size)
    (hi : 1232 ≤ i.val ∧ i.val < 1260) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
