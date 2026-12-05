import DegreeFourStarDenseGram
import DegreeFourStarNinetyOneContext
import DegreeFourStarNinetyOneModels

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def atom24_0 : List (ℕ × ℤ) :=
  [(10, (-35788)), (16, (-18065)), (20, 41473), (24, (-10702)), (32, (-18065)), (36, 41473), (40, (-10702)), (48, (-5496)), (52, 23918), (56, (-10253)), (64, (-18065)), (68, 41473), (72, (-10702)), (80, (-5496)), (84, 23918), (88, (-10253)), (96, (-5496)), (100, 23918), (104, (-10253)), (116, 9869), (120, 4123)]
private def rows24 : GramRows := [(195783155932, atom24_0)]
private def codes24 : List ℕ := [10, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 80, 84, 88, 96, 100, 104, 116, 120]
private def ranks24 : Array ℕ := #[21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 1, 21, 21, 21, 2, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 21, 4, 21, 21, 21, 5, 21, 21, 21, 6, 21, 21, 21, 21, 21, 21, 21, 7, 21, 21, 21, 8, 21, 21, 21, 9, 21, 21, 21, 21, 21, 21, 21, 10, 21, 21, 21, 11, 21, 21, 21, 12, 21, 21, 21, 21, 21, 21, 21, 13, 21, 21, 21, 14, 21, 21, 21, 15, 21, 21, 21, 21, 21, 21, 21, 16, 21, 21, 21, 17, 21, 21, 21, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 19, 21, 21, 21, 20]
private def vectors24 : Erdos23RegularEight.DenseMomentVectors := [  (195783155932, #[(-35788), (-18065), 41473, (-10702), (-18065), 41473, (-10702), (-5496), 23918, (-10253), (-18065), 41473, (-10702), (-5496), 23918, (-10253), (-5496), 23918, (-10253), 9869, 4123])]
private theorem ranks24_checked : checkDenseRanks codes24 ranks24 = true := by decide +kernel
private theorem vectors24_checked : vectors24 = Erdos23RegularEight.prepareVectors codes24 rows24 := by decide +kernel
private theorem codes24_checked : rows24.all (fun r => r.2.all fun e => codes24.contains e.1) = true := by decide +kernel
private def source24 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101612 (by decide) (by decide +kernel) rows24 (denseGramCoeff codes24 vectors24 ranks24) (denseGramCoeff_eq codes24 rows24 vectors24 vectors24_checked (denseGramRows_covered codes24 rows24 codes24_checked) ranks24 ranks24_checked)
def group24 : TaggedGroup 25 8 Facts models :=
  ⟨source24, by decide, by decide, by decide +kernel, auto20, auto20_checked⟩

private def atom25_0 : List (ℕ × ℤ) :=
  [(8, (-22350)), (10, 43981), (16, (-22350)), (18, 43981), (26, (-9575)), (32, 22350), (36, (-43981)), (56, (-4507)), (64, 22350), (68, (-43981)), (88, (-4507)), (100, 9575), (104, 4507), (112, 4507)]
private def atom25_1 : List (ℕ × ℤ) :=
  [(8, (-59654)), (10, (-11146)), (16, 59654), (18, 11146), (32, (-4738)), (36, (-885)), (40, 25629), (48, (-21857)), (56, 1000), (64, 4738), (68, 885), (72, 21857), (80, (-25629)), (88, (-1000)), (104, 12586), (112, (-12586))]
private def atom25_2 : List (ℕ × ℤ) :=
  [(8, (-63)), (10, 47058), (16, (-63)), (18, 47058), (26, 23423), (32, 63), (36, (-47058)), (56, 3356), (64, 63), (68, (-47058)), (88, 3356), (100, (-23423)), (104, (-3356)), (112, (-3356))]
private def atom25_3 : List (ℕ × ℤ) :=
  [(8, 15411), (10, 45008), (16, 15411), (18, 45008), (26, (-21085)), (32, (-15411)), (36, (-45008)), (56, 3811), (64, (-15411)), (68, (-45008)), (88, 3811), (100, 21085), (104, (-3811)), (112, (-3811))]
private def atom25_4 : List (ℕ × ℤ) :=
  [(8, 30196), (10, (-24427)), (16, 30196), (18, (-24427)), (24, 1), (26, (-6398)), (32, 30196), (36, (-24427)), (40, 28133), (48, 28133), (56, (-12290)), (64, 30196), (68, (-24427)), (72, 28133), (80, 28133), (88, (-12290)), (96, 1), (100, (-6398)), (104, (-12290)), (112, (-12290)), (120, (-10687))]
private def atom25_5 : List (ℕ × ℤ) :=
  [(8, 41757), (10, (-20118)), (16, 41757), (18, (-20118)), (26, (-6784)), (32, 41757), (36, (-20118)), (40, (-9395)), (48, (-9395)), (56, (-13375)), (64, 41757), (68, (-20118)), (72, (-9395)), (80, (-9395)), (88, (-13375)), (100, (-6784)), (104, (-13375)), (112, (-13375)), (120, (-15680))]
private def rows25 : GramRows := [(760911073788, atom25_0), (582440130243, atom25_1), (660660561177, atom25_2), (72078070806, atom25_3), (945271358337, atom25_4), (301782061068, atom25_5)]
private def codes25 : List ℕ := [8, 10, 16, 18, 24, 26, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 96, 100, 104, 112, 120]
private def ranks25 : Array ℕ := #[21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 1, 21, 21, 21, 21, 21, 2, 21, 3, 21, 21, 21, 21, 21, 4, 21, 5, 21, 21, 21, 21, 21, 6, 21, 21, 21, 7, 21, 21, 21, 8, 21, 21, 21, 21, 21, 21, 21, 9, 21, 21, 21, 21, 21, 21, 21, 10, 21, 21, 21, 21, 21, 21, 21, 11, 21, 21, 21, 12, 21, 21, 21, 13, 21, 21, 21, 21, 21, 21, 21, 14, 21, 21, 21, 21, 21, 21, 21, 15, 21, 21, 21, 21, 21, 21, 21, 16, 21, 21, 21, 17, 21, 21, 21, 18, 21, 21, 21, 21, 21, 21, 21, 19, 21, 21, 21, 21, 21, 21, 21, 20]
private def vectors25 : Erdos23RegularEight.DenseMomentVectors := [  (760911073788, #[(-22350), 43981, (-22350), 43981, 0, (-9575), 22350, (-43981), 0, 0, (-4507), 22350, (-43981), 0, 0, (-4507), 0, 9575, 4507, 4507, 0]),
  (582440130243, #[(-59654), (-11146), 59654, 11146, 0, 0, (-4738), (-885), 25629, (-21857), 1000, 4738, 885, 21857, (-25629), (-1000), 0, 0, 12586, (-12586), 0]),
  (660660561177, #[(-63), 47058, (-63), 47058, 0, 23423, 63, (-47058), 0, 0, 3356, 63, (-47058), 0, 0, 3356, 0, (-23423), (-3356), (-3356), 0]),
  (72078070806, #[15411, 45008, 15411, 45008, 0, (-21085), (-15411), (-45008), 0, 0, 3811, (-15411), (-45008), 0, 0, 3811, 0, 21085, (-3811), (-3811), 0]),
  (945271358337, #[30196, (-24427), 30196, (-24427), 1, (-6398), 30196, (-24427), 28133, 28133, (-12290), 30196, (-24427), 28133, 28133, (-12290), 1, (-6398), (-12290), (-12290), (-10687)]),
  (301782061068, #[41757, (-20118), 41757, (-20118), 0, (-6784), 41757, (-20118), (-9395), (-9395), (-13375), 41757, (-20118), (-9395), (-9395), (-13375), 0, (-6784), (-13375), (-13375), (-15680)])]
private theorem ranks25_checked : checkDenseRanks codes25 ranks25 = true := by decide +kernel
private theorem vectors25_checked : vectors25 = Erdos23RegularEight.prepareVectors codes25 rows25 := by decide +kernel
private theorem codes25_checked : rows25.all (fun r => r.2.all fun e => codes25.contains e.1) = true := by decide +kernel
private def source25 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101740 (by decide) (by decide +kernel) rows25 (denseGramCoeff codes25 vectors25 ranks25) (denseGramCoeff_eq codes25 rows25 vectors25 vectors25_checked (denseGramRows_covered codes25 rows25 codes25_checked) ranks25 ranks25_checked)
def group25 : TaggedGroup 25 8 Facts models :=
  ⟨source25, by decide, by decide, by decide +kernel, auto8, auto8_checked⟩

end DegreeFourStarNinetyOne
