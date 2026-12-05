import DegreeFourStarDenseGram
import DegreeFourStarNinetyOneContext
import DegreeFourStarNinetyOneModels

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def atom20_0 : List (ℕ × ℤ) :=
  [(2, 42505), (8, (-30905)), (10, 3964), (12, 11820), (16, (-30905)), (18, 3964), (20, 11820), (24, (-34502)), (26, (-15670)), (28, 12313), (32, (-30905)), (34, 3964), (36, 11820), (40, (-34502)), (42, (-15670)), (44, 12313), (48, (-34502)), (50, (-15670)), (52, 12313), (58, (-9728)), (60, 2135)]
private def rows20 : GramRows := [(83067742728, atom20_0)]
private def codes20 : List ℕ := [2, 8, 10, 12, 16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 58, 60]
private def ranks20 : Array ℕ := #[21, 21, 0, 21, 21, 21, 21, 21, 1, 21, 2, 21, 3, 21, 21, 21, 4, 21, 5, 21, 6, 21, 21, 21, 7, 21, 8, 21, 9, 21, 21, 21, 10, 21, 11, 21, 12, 21, 21, 21, 13, 21, 14, 21, 15, 21, 21, 21, 16, 21, 17, 21, 18, 21, 21, 21, 21, 21, 19, 21, 20]
private def vectors20 : Erdos23RegularEight.DenseMomentVectors := [  (83067742728, #[42505, (-30905), 3964, 11820, (-30905), 3964, 11820, (-34502), (-15670), 12313, (-30905), 3964, 11820, (-34502), (-15670), 12313, (-34502), (-15670), 12313, (-9728), 2135])]
private theorem ranks20_checked : checkDenseRanks codes20 ranks20 = true := by decide +kernel
private theorem vectors20_checked : vectors20 = Erdos23RegularEight.prepareVectors codes20 rows20 := by decide +kernel
private theorem codes20_checked : rows20.all (fun r => r.2.all fun e => codes20.contains e.1) = true := by decide +kernel
private def source20 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 5) 1101 (by decide) (by decide +kernel) rows20 (denseGramCoeff codes20 vectors20 ranks20) (denseGramCoeff_eq codes20 rows20 vectors20 vectors20_checked (denseGramRows_covered codes20 rows20 codes20_checked) ranks20 ranks20_checked)
def group20 : TaggedGroup 25 8 Facts models :=
  ⟨source20, by decide, by decide, by decide +kernel, auto5, auto5_checked⟩

private def atom21_0 : List (ℕ × ℤ) :=
  [(4, (-12346)), (8, (-12346)), (12, 6724), (16, (-47912)), (18, 46942), (20, (-10422)), (24, (-10422)), (28, (-3569)), (32, (-47912)), (34, 46942), (36, (-10422)), (40, (-10422)), (44, (-3569)), (48, 1801), (50, 3193), (52, 7194), (56, 7194), (60, (-8656))]
private def atom21_1 : List (ℕ × ℤ) :=
  [(4, (-27498)), (8, (-27498)), (12, (-65204)), (16, 35198), (18, 19546), (20, 7788), (24, 7788), (28, 3818), (32, 35198), (34, 19546), (36, 7788), (40, 7788), (44, 3818), (50, 24349), (52, 3332), (56, 3332), (60, (-10367))]
private def atom21_2 : List (ℕ × ℤ) :=
  [(16, (-42474)), (18, (-45126)), (20, (-16785)), (24, (-16785)), (28, (-24416)), (32, 42474), (34, 45126), (36, 16785), (40, 16785), (44, 24416)]
private def atom21_3 : List (ℕ × ℤ) :=
  [(4, 16248), (8, 16248), (12, 36934), (16, 12838), (18, (-46752)), (20, 23275), (24, 23275), (28, 8084), (32, 12838), (34, (-46752)), (36, 23275), (40, 23275), (44, 8084), (50, (-32320)), (52, (-2674)), (56, (-2674)), (60, 7093)]
private def atom21_4 : List (ℕ × ℤ) :=
  [(4, 51756), (8, (-51756)), (20, 30061), (24, (-30061)), (36, 30061), (40, (-30061)), (52, 22672), (56, (-22672))]
private def rows21 : GramRows := [(11764090728, atom21_0), (49286844360, atom21_1), (444163770864, atom21_2), (178726897548, atom21_3), (73845652968, atom21_4)]
private def codes21 : List ℕ := [4, 8, 12, 16, 18, 20, 24, 28, 32, 34, 36, 40, 44, 48, 50, 52, 56, 60]
private def ranks21 : Array ℕ := #[18, 18, 18, 18, 0, 18, 18, 18, 1, 18, 18, 18, 2, 18, 18, 18, 3, 18, 4, 18, 5, 18, 18, 18, 6, 18, 18, 18, 7, 18, 18, 18, 8, 18, 9, 18, 10, 18, 18, 18, 11, 18, 18, 18, 12, 18, 18, 18, 13, 18, 14, 18, 15, 18, 18, 18, 16, 18, 18, 18, 17]
private def vectors21 : Erdos23RegularEight.DenseMomentVectors := [  (11764090728, #[(-12346), (-12346), 6724, (-47912), 46942, (-10422), (-10422), (-3569), (-47912), 46942, (-10422), (-10422), (-3569), 1801, 3193, 7194, 7194, (-8656)]),
  (49286844360, #[(-27498), (-27498), (-65204), 35198, 19546, 7788, 7788, 3818, 35198, 19546, 7788, 7788, 3818, 0, 24349, 3332, 3332, (-10367)]),
  (444163770864, #[0, 0, 0, (-42474), (-45126), (-16785), (-16785), (-24416), 42474, 45126, 16785, 16785, 24416, 0, 0, 0, 0, 0]),
  (178726897548, #[16248, 16248, 36934, 12838, (-46752), 23275, 23275, 8084, 12838, (-46752), 23275, 23275, 8084, 0, (-32320), (-2674), (-2674), 7093]),
  (73845652968, #[51756, (-51756), 0, 0, 0, 30061, (-30061), 0, 0, 0, 30061, (-30061), 0, 0, 0, 22672, (-22672), 0])]
private theorem ranks21_checked : checkDenseRanks codes21 ranks21 = true := by decide +kernel
private theorem vectors21_checked : vectors21 = Erdos23RegularEight.prepareVectors codes21 rows21 := by decide +kernel
private theorem codes21_checked : rows21.all (fun r => r.2.all fun e => codes21.contains e.1) = true := by decide +kernel
private def source21 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 5) 1118 (by decide) (by decide +kernel) rows21 (denseGramCoeff codes21 vectors21 ranks21) (denseGramCoeff_eq codes21 rows21 vectors21 vectors21_checked (denseGramRows_covered codes21 rows21 codes21_checked) ranks21 ranks21_checked)
def group21 : TaggedGroup 25 8 Facts models :=
  ⟨source21, by decide, by decide, by decide +kernel, auto6, auto6_checked⟩

end DegreeFourStarNinetyOne
