import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, some (361, 0x854610327), some (361, 0x754610328)],
  #[none, none, none, none, none, none, none, some (655, 0x854610327), some (655, 0x710654328)],
  #[some (428, 0x173286540), some (428, 0x73286541), none, none, none, none, some (428, 0x875410326), some (622, 0x108654327), some (428, 0x675410328)],
  #[none, none, none, none, none, none, none, some (358, 0x865421037), some (358, 0x765421038)],
  #[none, none, none, none, none, none, none, some (550, 0x654821037), some (550, 0x210765438)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (249, 0x765432108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (74, 0x754613208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (357, 0x846510327), some (357, 0x746510328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (629, 0x746512308)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (338, 0x865402137), some (338, 0x765402138)],
  #[some (517, 0x213648570), none, some (521, 0x13465782), none, none, none, none, none, some (87, 0x754631028)],
  #[some (175, 0x123654870), none, some (175, 0x301456872), none, none, none, none, some (423, 0x864520317), some (423, 0x764520318)],
  #[none, none, none, none, none, none, none, none, some (552, 0x675432108)],
  #[some (413, 0x132786540), some (413, 0x32786541), none, none, none, none, none, none, some (297, 0x654710328)],
  #[none, none, none, none, none, none, none, none, some (291, 0x764510328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (116, 0x103257648)],
  #[none, none, none, none, none, none, none, none, some (284, 0x765402318)],
  #[none, none, none, none, none, none, none, some (334, 0x864532107), some (334, 0x764532108)],
  #[none, none, none, none, none, none, some (386, 0x875413206), some (386, 0x865413207), some (386, 0x765413208)],
  #[none, none, some (177, 0x310478562), none, none, none, none, none, some (157, 0x745632108)],
  #[none, none, some (414, 0x310487562), some (414, 0x210487563), none, none, none, some (424, 0x864532107), some (424, 0x764532108)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1848 = true := by
  decide +kernel

theorem window66 (i : Fin masks9.maskArray.size)
    (hi : 1848 ≤ i.val ∧ i.val < 1876) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
