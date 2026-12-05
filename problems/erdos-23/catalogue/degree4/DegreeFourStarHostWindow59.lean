import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (545, 0x71652438)],
  #[some (158, 0x123745680), none, none, none, none, none, none, none, some (90, 0x657432108)],
  #[none, none, none, none, none, none, none, none, some (190, 0x760513248)],
  #[some (523, 0x123745680), some (243, 0x203465871), none, none, none, none, none, some (523, 0x865043217), some (243, 0x675423108)],
  #[none, none, none, none, none, none, none, some (538, 0x860513247), some (538, 0x706153428)],
  #[none, none, none, none, none, none, some (184, 0x547321086), some (666, 0x865041327), some (184, 0x17234568)],
  #[none, none, none, none, none, none, none, none, some (78, 0x756432108)],
  #[none, none, none, none, none, none, none, none, some (471, 0x765041328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (479, 0x61725348)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, some (82, 0x543621087), some (82, 0x12634578)],
  #[none, none, none, none, none, none, none, none, some (73, 0x12364578)],
  #[none, none, none, none, none, none, none, none, some (79, 0x765410328)],
  #[none, none, none, none, none, none, none, none, some (437, 0x765041328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (266, 0x670132458)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (143, 0x32167458)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (80, 0x765401328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (111, 0x765043218)],
  #[none, none, none, none, none, none, none, none, none]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1652 = true := by
  decide +kernel

theorem window59 (i : Fin masks9.maskArray.size)
    (hi : 1652 ≤ i.val ∧ i.val < 1680) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
