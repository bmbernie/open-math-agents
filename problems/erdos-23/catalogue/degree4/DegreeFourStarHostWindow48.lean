import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, some (210, 0x327461085), none, none, some (201, 0x671045328)],
  #[none, none, none, none, none, none, some (577, 0x107482536), none, some (512, 0x753264108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, some (571, 0x328461075), none, some (614, 0x861054327), none],
  #[none, none, none, none, none, none, some (608, 0x871053246), none, none],
  #[none, none, none, none, none, none, some (607, 0x871052436), none, none],
  #[none, none, none, none, none, none, some (619, 0x871054326), none, none],
  #[none, none, none, none, none, none, some (540, 0x781054326), none, none],
  #[none, none, none, none, none, none, some (569, 0x870154326), none, none],
  #[none, none, none, none, none, none, some (568, 0x871054326), none, none],
  #[none, none, none, none, none, none, some (617, 0x871054326), none, none],
  #[none, none, none, none, none, none, some (620, 0x871054326), none, none],
  #[none, none, none, none, none, some (673, 0x843276105), some (430, 0x781054326), some (430, 0x681054327), none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (337, 0x124387650), some (337, 0x24387651), none, none, none, none, none, none, none],
  #[some (392, 0x214387650), some (392, 0x204387651), some (392, 0x104387652), none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[some (391, 0x214387650), some (391, 0x204387651), some (391, 0x104387652), none, none, none, none, none, none],
  #[some (384, 0x213465780), some (384, 0x203465781), some (384, 0x103465782), none, none, none, none, none, none],
  #[none, none, none, none, none, some (411, 0x674382105), some (411, 0x574382106), none, some (551, 0x210765438)],
  #[some (339, 0x124378650), some (339, 0x24378651), none, none, none, none, none, none, none],
  #[none, none, none, none, none, some (427, 0x674382105), some (427, 0x574382106), none, some (657, 0x710265438)],
  #[some (394, 0x214387650), some (394, 0x204387651), some (394, 0x104387652), none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1344 = true := by
  decide +kernel

theorem window48 (i : Fin masks9.maskArray.size)
    (hi : 1344 ≤ i.val ∧ i.val < 1372) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
