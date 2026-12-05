import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, none, none, none, some (146, 0x13276548)],
  #[some (495, 0x132745680), some (317, 0x203457861), none, none, none, none, none, none, some (240, 0x567403128)],
  #[some (165, 0x132748650), none, none, none, none, none, none, none, some (294, 0x657410328)],
  #[none, none, none, none, none, none, none, none, some (176, 0x765013248)],
  #[some (528, 0x132748650), some (274, 0x320486571), none, none, none, none, none, some (528, 0x865041327), some (274, 0x657413208)],
  #[some (547, 0x213754860), some (343, 0x230458671), some (343, 0x130458672), none, none, none, some (343, 0x857432106), some (547, 0x865034217), some (343, 0x657432108)],
  #[some (546, 0x213654870), some (416, 0x203458761), some (416, 0x103458762), none, none, none, none, some (342, 0x856432107), some (342, 0x756432108)],
  #[none, none, none, none, none, none, none, some (375, 0x856432107), some (375, 0x756432108)],
  #[none, some (354, 0x230456781), some (354, 0x130456782), none, none, none, none, some (282, 0x568432107), some (242, 0x576034218)],
  #[none, some (332, 0x230465871), some (332, 0x130465872), none, none, none, none, none, some (138, 0x657430218)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, some (239, 0x230457861), none, none, none, none, none, none, some (239, 0x567420138)],
  #[none, some (382, 0x234058761), some (382, 0x134058762), none, none, none, none, some (382, 0x856032147), some (382, 0x756032148)],
  #[none, none, none, none, none, none, none, none, some (302, 0x657432108)],
  #[none, some (341, 0x234078651), some (341, 0x134078652), none, none, none, none, none, some (231, 0x657034218)],
  #[none, none, none, none, none, none, none, none, some (301, 0x213076548)],
  #[none, none, none, none, none, none, none, none, some (310, 0x765432108)],
  #[none, none, none, none, none, none, none, some (379, 0x865432107), some (379, 0x765432108)],
  #[none, some (404, 0x324087651), some (404, 0x314087652), some (404, 0x214087653), none, none, none, some (316, 0x658432107), some (316, 0x657032148)],
  #[none, none, none, none, none, none, some (389, 0x875403216), some (389, 0x865403217), some (389, 0x765403218)],
  #[none, some (401, 0x320458761), some (401, 0x310458762), some (401, 0x210458763), none, none, some (383, 0x758432106), some (383, 0x658432107), some (320, 0x576032148)],
  #[some (554, 0x321786540), some (403, 0x320478651), some (403, 0x310478652), some (403, 0x210478653), none, some (403, 0x867403215), some (403, 0x857403216), some (554, 0x865032147), some (403, 0x657403218)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (254, 0x765432108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (81, 0x765410328)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (628, 0x71635428)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1820 = true := by
  decide +kernel

theorem window65 (i : Fin masks9.maskArray.size)
    (hi : 1820 ≤ i.val ∧ i.val < 1848) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
