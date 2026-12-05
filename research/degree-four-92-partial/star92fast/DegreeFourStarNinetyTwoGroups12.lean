import DegreeFourStarGramSquare
import DegreeFourStarDenseGram
import DegreeFourStarNinetyTwoContext
import DegreeFourStarNinetyTwoModels

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def atom24_0 : List (ℕ × ℤ) :=
  [(10, (-35788)), (16, (-18065)), (20, 41473), (24, (-10702)), (32, (-18065)), (36, 41473), (40, (-10702)), (48, (-5496)), (52, 23918), (56, (-10253)), (64, (-18065)), (68, 41473), (72, (-10702)), (80, (-5496)), (84, 23918), (88, (-10253)), (96, (-5496)), (100, 23918), (104, (-10253)), (116, 9869), (120, 4123)]
private def atom24_1 : List (ℕ × ℤ) :=
  [(10, (-47723)), (16, 21940), (20, (-2250)), (24, (-10047)), (32, 21940), (36, (-2250)), (40, (-10047)), (48, 36878), (52, 4444), (56, 4825), (64, 21940), (68, (-2250)), (72, (-10047)), (80, 36878), (84, 4444), (88, 4825), (96, 36878), (100, 4444), (104, 4825), (116, (-12032)), (120, 40082)]
private def rows24 : GramRows := [(3275666027432, atom24_0), (1173093658120, atom24_1)]
private def codes24 : List ℕ := [10, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 80, 84, 88, 96, 100, 104, 116, 120]
private def ranks24 : Array ℕ := #[21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 1, 21, 21, 21, 2, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 21, 4, 21, 21, 21, 5, 21, 21, 21, 6, 21, 21, 21, 21, 21, 21, 21, 7, 21, 21, 21, 8, 21, 21, 21, 9, 21, 21, 21, 21, 21, 21, 21, 10, 21, 21, 21, 11, 21, 21, 21, 12, 21, 21, 21, 21, 21, 21, 21, 13, 21, 21, 21, 14, 21, 21, 21, 15, 21, 21, 21, 21, 21, 21, 21, 16, 21, 21, 21, 17, 21, 21, 21, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 19, 21, 21, 21, 20]
private def vectors24 : Erdos23RegularEight.DenseMomentVectors := [  (3275666027432, #[(-35788), (-18065), 41473, (-10702), (-18065), 41473, (-10702), (-5496), 23918, (-10253), (-18065), 41473, (-10702), (-5496), 23918, (-10253), (-5496), 23918, (-10253), 9869, 4123]),
  (1173093658120, #[(-47723), 21940, (-2250), (-10047), 21940, (-2250), (-10047), 36878, 4444, 4825, 21940, (-2250), (-10047), 36878, 4444, 4825, 36878, 4444, 4825, (-12032), 40082])]
private theorem ranks24_checked : checkDenseRanks codes24 ranks24 = true := by decide +kernel
private theorem vectors24_checked : vectors24 = Erdos23RegularEight.prepareVectors codes24 rows24 := by decide +kernel
private theorem codes24_checked : rows24.all (fun r => r.2.all fun e => codes24.contains e.1) = true := by decide +kernel
private def source24 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101612 (by decide) (by decide +kernel) rows24 (denseGramCoeff codes24 vectors24 ranks24) (denseGramCoeff_eq codes24 rows24 vectors24 vectors24_checked (denseGramRows_covered codes24 rows24 codes24_checked) ranks24 ranks24_checked)
def group24 : TaggedGroup 25 8 Facts models :=
  ⟨source24, by decide, by decide, by decide +kernel, auto5, auto5_checked⟩

private def atom25_0 : List (ℕ × ℤ) :=
  [(8, (-13649)), (10, (-44753)), (16, (-13649)), (18, (-44753)), (26, (-24929)), (32, 13649), (36, 44753), (56, 393), (64, 13649), (68, 44753), (88, 393), (100, 24929), (104, (-393)), (112, (-393))]
private def atom25_1 : List (ℕ × ℤ) :=
  [(8, (-1551)), (10, (-42638)), (16, (-1551)), (18, (-42638)), (26, 36835), (32, 1551), (36, 42638), (56, (-1076)), (64, 1551), (68, 42638), (88, (-1076)), (100, (-36835)), (104, 1076), (112, 1076)]
private def atom25_2 : List (ℕ × ℤ) :=
  [(8, (-22350)), (10, 43981), (16, (-22350)), (18, 43981), (26, (-9575)), (32, 22350), (36, (-43981)), (56, (-4507)), (64, 22350), (68, (-43981)), (88, (-4507)), (100, 9575), (104, 4507), (112, 4507)]
private def atom25_3 : List (ℕ × ℤ) :=
  [(8, (-50316)), (10, (-38407)), (16, 50316), (18, 38407), (32, 981), (36, 749), (40, (-21823)), (48, 22691), (56, 14), (64, (-981)), (68, (-749)), (72, (-22691)), (80, 21823), (88, (-14)), (104, (-733)), (112, 733)]
private def atom25_4 : List (ℕ × ℤ) :=
  [(8, 25959), (10, 33414), (16, 25959), (18, 33414), (26, 37671), (32, (-25959)), (36, (-33414)), (56, 205), (64, (-25959)), (68, (-33414)), (88, 205), (100, (-37671)), (104, (-205)), (112, (-205))]
private def atom25_5 : List (ℕ × ℤ) :=
  [(8, 30196), (10, (-24427)), (16, 30196), (18, (-24427)), (24, 1), (26, (-6398)), (32, 30196), (36, (-24427)), (40, 28133), (48, 28133), (56, (-12290)), (64, 30196), (68, (-24427)), (72, 28133), (80, 28133), (88, (-12290)), (96, 1), (100, (-6398)), (104, (-12290)), (112, (-12290)), (120, (-10687))]
private def atom25_6 : List (ℕ × ℤ) :=
  [(8, 41757), (10, (-20118)), (16, 41757), (18, (-20118)), (26, (-6784)), (32, 41757), (36, (-20118)), (40, (-9395)), (48, (-9395)), (56, (-13375)), (64, 41757), (68, (-20118)), (72, (-9395)), (80, (-9395)), (88, (-13375)), (100, (-6784)), (104, (-13375)), (112, (-13375)), (120, (-15680))]
private def rows25 : GramRows := [(670732378869, atom25_0), (1285716381864, atom25_1), (2269282279056, atom25_2), (414469766256, atom25_3), (1809597007212, atom25_4), (3319176144111, atom25_5), (1850479942059, atom25_6)]
private def codes25 : List ℕ := [8, 10, 16, 18, 24, 26, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 96, 100, 104, 112, 120]
private def ranks25 : Array ℕ := #[21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 1, 21, 21, 21, 21, 21, 2, 21, 3, 21, 21, 21, 21, 21, 4, 21, 5, 21, 21, 21, 21, 21, 6, 21, 21, 21, 7, 21, 21, 21, 8, 21, 21, 21, 21, 21, 21, 21, 9, 21, 21, 21, 21, 21, 21, 21, 10, 21, 21, 21, 21, 21, 21, 21, 11, 21, 21, 21, 12, 21, 21, 21, 13, 21, 21, 21, 21, 21, 21, 21, 14, 21, 21, 21, 21, 21, 21, 21, 15, 21, 21, 21, 21, 21, 21, 21, 16, 21, 21, 21, 17, 21, 21, 21, 18, 21, 21, 21, 21, 21, 21, 21, 19, 21, 21, 21, 21, 21, 21, 21, 20]
private def vectors25 : Erdos23RegularEight.DenseMomentVectors := [  (670732378869, #[(-13649), (-44753), (-13649), (-44753), 0, (-24929), 13649, 44753, 0, 0, 393, 13649, 44753, 0, 0, 393, 0, 24929, (-393), (-393), 0]),
  (1285716381864, #[(-1551), (-42638), (-1551), (-42638), 0, 36835, 1551, 42638, 0, 0, (-1076), 1551, 42638, 0, 0, (-1076), 0, (-36835), 1076, 1076, 0]),
  (2269282279056, #[(-22350), 43981, (-22350), 43981, 0, (-9575), 22350, (-43981), 0, 0, (-4507), 22350, (-43981), 0, 0, (-4507), 0, 9575, 4507, 4507, 0]),
  (414469766256, #[(-50316), (-38407), 50316, 38407, 0, 0, 981, 749, (-21823), 22691, 14, (-981), (-749), (-22691), 21823, (-14), 0, 0, (-733), 733, 0]),
  (1809597007212, #[25959, 33414, 25959, 33414, 0, 37671, (-25959), (-33414), 0, 0, 205, (-25959), (-33414), 0, 0, 205, 0, (-37671), (-205), (-205), 0]),
  (3319176144111, #[30196, (-24427), 30196, (-24427), 1, (-6398), 30196, (-24427), 28133, 28133, (-12290), 30196, (-24427), 28133, 28133, (-12290), 1, (-6398), (-12290), (-12290), (-10687)]),
  (1850479942059, #[41757, (-20118), 41757, (-20118), 0, (-6784), 41757, (-20118), (-9395), (-9395), (-13375), 41757, (-20118), (-9395), (-9395), (-13375), 0, (-6784), (-13375), (-13375), (-15680)])]
private theorem ranks25_checked : checkDenseRanks codes25 ranks25 = true := by decide +kernel
private theorem vectors25_checked : vectors25 = Erdos23RegularEight.prepareVectors codes25 rows25 := by decide +kernel
private theorem codes25_checked : rows25.all (fun r => r.2.all fun e => codes25.contains e.1) = true := by decide +kernel
private def source25 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101740 (by decide) (by decide +kernel) rows25 (denseGramCoeff codes25 vectors25 ranks25) (denseGramCoeff_eq codes25 rows25 vectors25 vectors25_checked (denseGramRows_covered codes25 rows25 codes25_checked) ranks25 ranks25_checked)
def group25 : TaggedGroup 25 8 Facts models :=
  ⟨source25, by decide, by decide, by decide +kernel, auto6, auto6_checked⟩

private def domain24 : List ℕ := [10, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 80, 84, 88, 96, 100, 104, 116, 120]
private def rankOf24 (a : ℕ) := ranks24[a]?.getD codes24.length
private def orbitRanks24 : List (List (ℕ × ℕ)) := [
  [(0, 0), (1, 10), (2, 11), (3, 12), (4, 4), (5, 5), (6, 6), (7, 16), (8, 17), (9, 18), (10, 1), (11, 2), (12, 3), (13, 13), (14, 14), (15, 15), (16, 7), (17, 8), (18, 9), (19, 19), (20, 20)],
  [(0, 0), (1, 10), (2, 11), (3, 12), (4, 1), (5, 2), (6, 3), (7, 13), (8, 14), (9, 15), (10, 4), (11, 5), (12, 6), (13, 16), (14, 17), (15, 18), (16, 7), (17, 8), (18, 9), (19, 19), (20, 20)],
  [(0, 0), (1, 4), (2, 5), (3, 6), (4, 10), (5, 11), (6, 12), (7, 16), (8, 17), (9, 18), (10, 1), (11, 2), (12, 3), (13, 7), (14, 8), (15, 9), (16, 13), (17, 14), (18, 15), (19, 19), (20, 20)],
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14), (9, 15), (10, 4), (11, 5), (12, 6), (13, 7), (14, 8), (15, 9), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20)],
  [(0, 0), (1, 4), (2, 5), (3, 6), (4, 1), (5, 2), (6, 3), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 16), (14, 17), (15, 18), (16, 13), (17, 14), (18, 15), (19, 19), (20, 20)],
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20)]]
private theorem orbitRanks24_ok : orbitRanks24 = oneOrbitRanks domain24 rankOf24 auto5 := by decide +kernel
private theorem rankSigns24_ok : checkRankSigns orbitRanks24 vectors24 = true := by decide +kernel
private theorem domain24_ok : checkOneOrbitSigns domain24 vectors24 rankOf24 auto5 = true :=
  checkOneOrbitSigns_of_ranks domain24 vectors24 rankOf24 auto5 orbitRanks24 orbitRanks24_ok rankSigns24_ok
def orbitGroup24 : OrbitTaggedGroup 25 8 Facts models :=
  OrbitTaggedGroup.ofSignedGramOne (k := 6) group24 101612 (by decide) (by decide +kernel) rows24
    vectors24 rankOf24 (denseGramCoeff_eq codes24 rows24 vectors24 vectors24_checked (denseGramRows_covered codes24 rows24 codes24_checked) ranks24 ranks24_checked) rfl auto5 auto5_checked domain24 domain24_ok
def orbitGroup25 : OrbitTaggedGroup 25 8 Facts models := .ofTagged group25
end DegreeFourStarNinetyTwo
