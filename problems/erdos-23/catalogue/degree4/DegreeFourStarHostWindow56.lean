import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (2, 0x765410328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (101, 0x764513208)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (435, 0x765041328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (321, 0x865410327), some (321, 0x765410328)],
  #[none, none, none, none, none, none, none, some (498, 0x865403217), some (498, 0x765043218)],
  #[none, none, none, none, none, none, none, some (584, 0x865410327), some (584, 0x761054328)],
  #[none, none, none, none, none, none, none, none, some (640, 0x765410328)],
  #[none, none, none, none, none, none, none, none, some (444, 0x650741328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (220, 0x432586017), none],
  #[none, none, none, none, none, none, none, some (211, 0x542310867), none],
  #[none, none, none, none, none, none, none, some (215, 0x543286107), none],
  #[none, none, none, none, none, none, none, none, some (267, 0x764510328)],
  #[none, none, none, none, none, none, none, none, some (482, 0x765041328)],
  #[some (83, 0x235147860), none, none, none, none, none, none, none, some (148, 0x674153208)],
  #[none, none, none, none, none, none, none, none, some (467, 0x617045328)],
  #[none, none, none, none, none, none, none, some (14, 0x456312087), some (475, 0x12637548)],
  #[none, none, none, none, none, none, none, none, some (75, 0x21354768)],
  #[none, none, none, none, none, none, none, none, some (228, 0x765401328)],
  #[none, none, none, none, none, none, none, none, some (559, 0x760514328)],
  #[none, none, none, none, none, none, none, none, some (109, 0x32517648)],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1568 = true := by
  decide +kernel

theorem window56 (i : Fin masks9.maskArray.size)
    (hi : 1568 ≤ i.val ∧ i.val < 1596) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
