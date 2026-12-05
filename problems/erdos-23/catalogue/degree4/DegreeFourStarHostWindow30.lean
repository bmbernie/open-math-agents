import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, some (26, 0x305421876), none, some (434, 0x721045638)],
  #[none, none, none, none, none, none, none, some (218, 0x215480637), none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (246, 0x154268307), none],
  #[none, none, none, none, none, none, none, some (41, 0x521460387), none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (94, 0x721506438)],
  #[none, none, none, none, none, none, none, some (583, 0x852164307), none],
  #[none, none, none, none, none, none, none, some (486, 0x852164307), none],
  #[none, none, none, none, none, none, none, some (588, 0x852160437), none],
  #[none, none, none, none, none, none, none, some (609, 0x852164307), none],
  #[none, none, none, none, none, none, none, some (668, 0x821560347), none],
  #[none, none, none, none, none, none, none, some (587, 0x821506437), none],
  #[none, none, none, none, none, none, none, some (669, 0x852160437), none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (305, 0x214387650), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some (326, 0x754380216), some (326, 0x654380217), none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, some (347, 0x754382106), some (347, 0x654382107), none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (68, 0x124357860), none, none, none, none, none, none, none, none],
  #[some (45, 0x132457680), none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 840 = true := by
  decide +kernel

theorem window30 (i : Fin masks9.maskArray.size)
    (hi : 840 ≤ i.val ∧ i.val < 868) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
