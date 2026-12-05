import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[some (292, 0x214387650), none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (661, 0x752063148)],
  #[none, none, none, none, none, some (480, 0x634278105), none, none, some (480, 0x701265438)],
  #[none, none, none, none, none, none, none, some (594, 0x861045327), none],
  #[none, none, none, none, none, none, none, some (530, 0x860154327), none],
  #[none, none, none, none, none, none, none, some (615, 0x861054327), none],
  #[none, none, none, none, none, none, none, some (598, 0x801625437), some (598, 0x702516438)],
  #[none, none, none, none, none, none, none, some (456, 0x21843657), none],
  #[none, none, none, none, none, none, none, some (644, 0x802156437), none],
  #[none, none, none, none, none, none, none, some (592, 0x802165437), none],
  #[none, none, none, none, none, none, none, some (671, 0x802165437), none],
  #[none, none, none, none, none, none, none, some (355, 0x802165437), some (355, 0x702165438)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (322, 0x124385760), some (322, 0x24385761), none, none, none, none, none, none, none],
  #[some (135, 0x124385760), none, none, none, none, none, none, none, none],
  #[some (351, 0x124385760), some (351, 0x24385761), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (621, 0x107652438)],
  #[none, none, none, none, none, none, none, none, none],
  #[some (327, 0x124378560), some (327, 0x24378561), none, none, none, none, none, none, none],
  #[some (141, 0x132487650), none, none, none, none, none, none, none, none],
  #[some (346, 0x132476580), some (346, 0x32476581), none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (606, 0x761053248)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1120 = true := by
  decide +kernel

theorem window40 (i : Fin masks9.maskArray.size)
    (hi : 1120 ≤ i.val ∧ i.val < 1148) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
