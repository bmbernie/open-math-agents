import DegreeFourStarHostData

namespace DegreeFourStarHostCoverage
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage
open Erdos23Catalogue.RootedEnumeration TriangleFreeTenCoverage

private def rows : Array (Array (Option RootedWitness)) := #[
  #[none, none, none, none, none, some (508, 0x734062185), none, some (508, 0x543602187), some (639, 0x602157348)],
  #[none, none, none, none, none, none, none, none, some (485, 0x756043218)],
  #[none, none, none, none, none, none, some (491, 0x742153086), some (493, 0x642513087), some (89, 0x35124678)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (183, 0x756403218)],
  #[none, none, none, none, none, none, none, none, some (188, 0x756042138)],
  #[none, none, none, none, none, none, some (59, 0x421758036), none, some (155, 0x570346218)],
  #[none, none, none, none, none, none, none, some (533, 0x856403217), some (536, 0x756042138)],
  #[none, none, none, none, none, none, some (656, 0x721485036), some (633, 0x568432107), some (196, 0x570346218)],
  #[none, none, none, none, none, none, none, none, some (631, 0x567432108)],
  #[none, none, none, none, none, none, none, none, some (164, 0x750632148)],
  #[none, none, none, none, none, none, none, none, some (278, 0x570321468)],
  #[none, none, none, none, none, none, none, none, some (129, 0x642175038)],
  #[none, none, none, none, none, none, none, none, some (632, 0x567432108)],
  #[none, none, none, none, none, none, none, none, none],
  #[none, none, none, none, none, none, none, none, some (171, 0x750623418)],
  #[none, none, none, none, none, none, some (57, 0x214705836), none, some (125, 0x507342168)],
  #[none, none, none, none, none, none, none, some (407, 0x850634217), some (407, 0x750634218)],
  #[none, none, none, none, none, none, some (543, 0x421785036), some (527, 0x850632147), some (281, 0x570321468)],
  #[none, none, none, none, none, none, none, none, some (293, 0x765421308)],
  #[none, some (325, 0x230465781), some (325, 0x130465782), none, none, none, none, none, some (167, 0x765042138)],
  #[some (578, 0x217384650), some (410, 0x203478651), some (410, 0x103478652), none, none, none, none, none, some (232, 0x657403218)],
  #[none, some (421, 0x204376581), some (421, 0x104376582), none, none, none, none, none, some (166, 0x765032148)],
  #[some (504, 0x123748650), some (319, 0x203465871), none, none, none, none, none, none, some (313, 0x657420138)],
  #[none, none, none, none, none, some (409, 0x643718205), some (409, 0x543718206), none, some (114, 0x21736548)],
  #[some (579, 0x217384650), some (415, 0x203465871), some (415, 0x103465872), none, none, none, none, some (529, 0x865042137), some (277, 0x657421308)],
  #[none, none, none, none, none, some (419, 0x647321085), some (419, 0x547321086), some (658, 0x865021347), some (168, 0x21736548)],
  #[none, none, none, none, none, none, none, none, some (289, 0x765413208)]
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem checked : checkEligibleWindow (n := 9) (by decide) masks9 degreeFourStars9 rows 1792 = true := by
  decide +kernel

theorem window64 (i : Fin masks9.maskArray.size)
    (hi : 1792 ≤ i.val ∧ i.val < 1820) (root : Fin 9)
    (hr : Eligible (matrix 9 masks9.maskArray[i.val]) root) :
    ∃ target ∈ degreeFourStars9.maskArray.toList, ∃ code,
      validPerm 9 (by decide) masks9.maskArray[i.val] target code ∧
      decodePerm 9 (by decide) code 0 = root :=
  checkedEligibleWindow checked i hi root hr

end DegreeFourStarHostCoverage
