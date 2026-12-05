import DegreeFourStarGramSquare
import DegreeFourStarDenseGram
import DegreeFourStarNinetyTwoContext
import DegreeFourStarNinetyTwoModels

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def atom26_0 : List (ℕ × ℤ) :=
  [(8, (-26998)), (18, 18100), (24, 9772), (32, (-29227)), (36, 32796), (40, (-33969)), (48, (-8842)), (56, (-23494)), (64, (-29227)), (68, 32796), (72, (-33969)), (80, (-8842)), (88, (-23494)), (100, 12255), (104, (-8591)), (112, (-16701)), (120, (-30289))]
private def atom26_1 : List (ℕ × ℤ) :=
  [(8, (-29618)), (18, 43568), (24, (-3122)), (32, (-27144)), (36, 26833), (40, (-35081)), (48, (-27831)), (56, 4312), (64, (-27144)), (68, 26833), (72, (-35081)), (80, (-27831)), (88, 4312), (100, 2968), (104, 7779), (112, 10126), (120, (-9043))]
private def atom26_2 : List (ℕ × ℤ) :=
  [(32, (-45406)), (36, (-44734)), (40, 10427), (48, (-28730)), (56, (-1754)), (64, 45406), (68, 44734), (72, (-10427)), (80, 28730), (88, 1754)]
private def atom26_3 : List (ℕ × ℤ) :=
  [(32, (-51905)), (36, (-23429)), (40, (-28381)), (48, (-16103)), (56, (-26309)), (64, 51905), (68, 23429), (72, 28381), (80, 16103), (88, 26309)]
private def atom26_4 : List (ℕ × ℤ) :=
  [(8, 18232), (18, 2046), (24, (-15104)), (32, (-35859)), (36, 47155), (40, (-6837)), (48, (-24715)), (56, (-198)), (64, (-35859)), (68, 47155), (72, (-6837)), (80, (-24715)), (88, (-198)), (100, (-121)), (104, (-277)), (112, (-33143)), (120, (-1635))]
private def atom26_5 : List (ℕ × ℤ) :=
  [(8, 36801), (18, (-62316)), (24, (-10309)), (32, 6726), (36, (-1651)), (40, 44572), (48, (-15963)), (56, (-701)), (64, 6726), (68, (-1651)), (72, 44572), (80, (-15963)), (88, (-701)), (100, 1797), (104, 4539), (112, 7184), (120, 868)]
private def atom26_6 : List (ℕ × ℤ) :=
  [(8, 47033), (18, (-41152)), (24, (-13901)), (32, 7473), (36, (-7383)), (40, 32331), (48, (-14889)), (56, (-27545)), (64, 7473), (68, (-7383)), (72, 32331), (80, (-14889)), (88, (-27545)), (100, 11299), (104, 35200), (112, 15299), (120, (-5315))]
private def atom26_7 : List (ℕ × ℤ) :=
  [(8, 8201), (18, 17381), (24, 5484), (32, 31885), (36, (-45594)), (40, 11978), (48, 21547), (56, 17156), (64, 31885), (68, (-45594)), (72, 11978), (80, 21547), (88, 17156), (100, (-34845)), (104, 5799), (112, 18387), (120, 4422)]
private def rows26 : GramRows := [(1898541839148, atom26_0), (1509785759220, atom26_1), (3755836531632, atom26_2), (1334885045388, atom26_3), (490010658084, atom26_4), (4903140263112, atom26_5), (501854995884, atom26_6), (2786754914700, atom26_7)]
private def codes26 : List ℕ := [8, 18, 24, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 100, 104, 112, 120]
private def ranks26 : Array ℕ := #[17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1, 17, 17, 17, 17, 17, 2, 17, 17, 17, 17, 17, 17, 17, 3, 17, 17, 17, 4, 17, 17, 17, 5, 17, 17, 17, 17, 17, 17, 17, 6, 17, 17, 17, 17, 17, 17, 17, 7, 17, 17, 17, 17, 17, 17, 17, 8, 17, 17, 17, 9, 17, 17, 17, 10, 17, 17, 17, 17, 17, 17, 17, 11, 17, 17, 17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 17, 17, 17, 14, 17, 17, 17, 17, 17, 17, 17, 15, 17, 17, 17, 17, 17, 17, 17, 16]
private def vectors26 : Erdos23RegularEight.DenseMomentVectors := [  (1898541839148, #[(-26998), 18100, 9772, (-29227), 32796, (-33969), (-8842), (-23494), (-29227), 32796, (-33969), (-8842), (-23494), 12255, (-8591), (-16701), (-30289)]),
  (1509785759220, #[(-29618), 43568, (-3122), (-27144), 26833, (-35081), (-27831), 4312, (-27144), 26833, (-35081), (-27831), 4312, 2968, 7779, 10126, (-9043)]),
  (3755836531632, #[0, 0, 0, (-45406), (-44734), 10427, (-28730), (-1754), 45406, 44734, (-10427), 28730, 1754, 0, 0, 0, 0]),
  (1334885045388, #[0, 0, 0, (-51905), (-23429), (-28381), (-16103), (-26309), 51905, 23429, 28381, 16103, 26309, 0, 0, 0, 0]),
  (490010658084, #[18232, 2046, (-15104), (-35859), 47155, (-6837), (-24715), (-198), (-35859), 47155, (-6837), (-24715), (-198), (-121), (-277), (-33143), (-1635)]),
  (4903140263112, #[36801, (-62316), (-10309), 6726, (-1651), 44572, (-15963), (-701), 6726, (-1651), 44572, (-15963), (-701), 1797, 4539, 7184, 868]),
  (501854995884, #[47033, (-41152), (-13901), 7473, (-7383), 32331, (-14889), (-27545), 7473, (-7383), 32331, (-14889), (-27545), 11299, 35200, 15299, (-5315)]),
  (2786754914700, #[8201, 17381, 5484, 31885, (-45594), 11978, 21547, 17156, 31885, (-45594), 11978, 21547, 17156, (-34845), 5799, 18387, 4422])]
private theorem ranks26_checked : checkDenseRanks codes26 ranks26 = true := by decide +kernel
private theorem vectors26_checked : vectors26 = Erdos23RegularEight.prepareVectors codes26 rows26 := by decide +kernel
private theorem codes26_checked : rows26.all (fun r => r.2.all fun e => codes26.contains e.1) = true := by decide +kernel
private def source26 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101752 (by decide) (by decide +kernel) rows26 (denseGramCoeff codes26 vectors26 ranks26) (denseGramCoeff_eq codes26 rows26 vectors26 vectors26_checked (denseGramRows_covered codes26 rows26 codes26_checked) ranks26 ranks26_checked)
def group26 : TaggedGroup 25 8 Facts models :=
  ⟨source26, by decide, by decide, by decide +kernel, auto1, auto1_checked⟩

private def atom27_0 : List (ℕ × ℤ) :=
  [(32, (-48958)), (36, (-44545)), (40, (-16674)), (48, (-16674)), (56, (-7927)), (64, 48958), (68, 44545), (72, 16674), (80, 16674), (88, 7927)]
private def atom27_1 : List (ℕ × ℤ) :=
  [(8, 43602), (16, (-43602)), (40, 20611), (48, (-20611)), (72, 20611), (80, (-20611)), (104, (-47427)), (112, 47427)]
private def atom27_2 : List (ℕ × ℤ) :=
  [(8, 46534), (16, (-46534)), (40, 36403), (48, (-36403)), (72, 36403), (80, (-36403)), (104, 13572), (112, (-13572))]
private def atom27_3 : List (ℕ × ℤ) :=
  [(8, 70660), (16, (-70660)), (40, 512), (48, (-512)), (72, 512), (80, (-512)), (104, 2582), (112, (-2582))]
private def rows27 : GramRows := [(1412147840070, atom27_0), (552440223408, atom27_1), (1563562470780, atom27_2), (404628161874, atom27_3)]
private def codes27 : List ℕ := [8, 16, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 104, 112]
private def ranks27 : Array ℕ := #[14, 14, 14, 14, 14, 14, 14, 14, 0, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 2, 14, 14, 14, 3, 14, 14, 14, 4, 14, 14, 14, 14, 14, 14, 14, 5, 14, 14, 14, 14, 14, 14, 14, 6, 14, 14, 14, 14, 14, 14, 14, 7, 14, 14, 14, 8, 14, 14, 14, 9, 14, 14, 14, 14, 14, 14, 14, 10, 14, 14, 14, 14, 14, 14, 14, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 14, 14, 14, 14, 14, 14, 14, 13]
private def vectors27 : Erdos23RegularEight.DenseMomentVectors := [  (1412147840070, #[0, 0, (-48958), (-44545), (-16674), (-16674), (-7927), 48958, 44545, 16674, 16674, 7927, 0, 0]),
  (552440223408, #[43602, (-43602), 0, 0, 20611, (-20611), 0, 0, 0, 20611, (-20611), 0, (-47427), 47427]),
  (1563562470780, #[46534, (-46534), 0, 0, 36403, (-36403), 0, 0, 0, 36403, (-36403), 0, 13572, (-13572)]),
  (404628161874, #[70660, (-70660), 0, 0, 512, (-512), 0, 0, 0, 512, (-512), 0, 2582, (-2582)])]
private theorem ranks27_checked : checkDenseRanks codes27 ranks27 = true := by decide +kernel
private theorem vectors27_checked : vectors27 = Erdos23RegularEight.prepareVectors codes27 rows27 := by decide +kernel
private theorem codes27_checked : rows27.all (fun r => r.2.all fun e => codes27.contains e.1) = true := by decide +kernel
private def source27 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101880 (by decide) (by decide +kernel) rows27 (denseGramCoeff codes27 vectors27 ranks27) (denseGramCoeff_eq codes27 rows27 vectors27 vectors27_checked (denseGramRows_covered codes27 rows27 codes27_checked) ranks27 ranks27_checked)
def group27 : TaggedGroup 25 8 Facts models :=
  ⟨source27, by decide, by decide, by decide +kernel, auto7, auto7_checked⟩

private def domain26 : List ℕ := [8, 18, 24, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 100, 104, 112, 120]
private def rankOf26 (a : ℕ) := ranks26[a]?.getD codes26.length
private def orbitRanks26 : List (List (ℕ × ℕ)) := [
  [(0, 0), (1, 1), (2, 2), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 13), (14, 14), (15, 15), (16, 16)],
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16)]]
private theorem orbitRanks26_ok : orbitRanks26 = oneOrbitRanks domain26 rankOf26 auto1 := by decide +kernel
private theorem rankSigns26_ok : checkRankSigns orbitRanks26 vectors26 = true := by decide +kernel
private theorem domain26_ok : checkOneOrbitSigns domain26 vectors26 rankOf26 auto1 = true :=
  checkOneOrbitSigns_of_ranks domain26 vectors26 rankOf26 auto1 orbitRanks26 orbitRanks26_ok rankSigns26_ok
def orbitGroup26 : OrbitTaggedGroup 25 8 Facts models :=
  OrbitTaggedGroup.ofSignedGramOne (k := 6) group26 101752 (by decide) (by decide +kernel) rows26
    vectors26 rankOf26 (denseGramCoeff_eq codes26 rows26 vectors26 vectors26_checked (denseGramRows_covered codes26 rows26 codes26_checked) ranks26 ranks26_checked) rfl auto1 auto1_checked domain26 domain26_ok
private def domain27 : List ℕ := [8, 16, 24, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 100, 104, 112, 120]
private def rankOf27 (a : ℕ) := ranks27[a]?.getD codes27.length
private def orbitRanks27 : List (List (ℕ × ℕ)) := [
  [(0, 1), (1, 0), (14, 14), (2, 7), (3, 8), (4, 10), (5, 9), (6, 11), (7, 2), (8, 3), (9, 5), (10, 4), (11, 6), (14, 14), (12, 13), (13, 12), (14, 14)],
  [(0, 0), (1, 1), (14, 14), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (7, 2), (8, 3), (9, 4), (10, 5), (11, 6), (14, 14), (12, 12), (13, 13), (14, 14)],
  [(0, 1), (1, 0), (14, 14), (2, 2), (3, 3), (4, 5), (5, 4), (6, 6), (7, 7), (8, 8), (9, 10), (10, 9), (11, 11), (14, 14), (12, 13), (13, 12), (14, 14)],
  [(0, 0), (1, 1), (14, 14), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (12, 12), (13, 13), (14, 14)]]
private theorem orbitRanks27_ok : orbitRanks27 = oneOrbitRanks domain27 rankOf27 auto7 := by decide +kernel
private theorem rankSigns27_ok : checkRankSigns orbitRanks27 vectors27 = true := by decide +kernel
private theorem domain27_ok : checkOneOrbitSigns domain27 vectors27 rankOf27 auto7 = true :=
  checkOneOrbitSigns_of_ranks domain27 vectors27 rankOf27 auto7 orbitRanks27 orbitRanks27_ok rankSigns27_ok
def orbitGroup27 : OrbitTaggedGroup 25 8 Facts models :=
  OrbitTaggedGroup.ofSignedGramOne (k := 6) group27 101880 (by decide) (by decide +kernel) rows27
    vectors27 rankOf27 (denseGramCoeff_eq codes27 rows27 vectors27 vectors27_checked (denseGramRows_covered codes27 rows27 codes27_checked) ranks27 ranks27_checked) rfl auto7 auto7_checked domain27 domain27_ok
end DegreeFourStarNinetyTwo
