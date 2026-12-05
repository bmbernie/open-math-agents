import DegreeFourStarDenseGram
import DegreeFourStarNinetyOneContext
import DegreeFourStarNinetyOneModels

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def atom22_0 : List (ℕ × ℤ) :=
  [(4, 19687), (8, 19687), (12, 23504), (16, 19687), (20, 23504), (24, 23504), (28, 19338), (34, (-65570)), (36, (-19343)), (40, (-19343)), (44, (-788)), (48, (-19343)), (52, (-788)), (56, (-788)), (60, 37179)]
private def rows22 : GramRows := [(47405958912, atom22_0)]
private def codes22 : List ℕ := [4, 8, 12, 16, 20, 24, 28, 34, 36, 40, 44, 48, 52, 56, 60]
private def ranks22 : Array ℕ := #[15, 15, 15, 15, 0, 15, 15, 15, 1, 15, 15, 15, 2, 15, 15, 15, 3, 15, 15, 15, 4, 15, 15, 15, 5, 15, 15, 15, 6, 15, 15, 15, 15, 15, 7, 15, 8, 15, 15, 15, 9, 15, 15, 15, 10, 15, 15, 15, 11, 15, 15, 15, 12, 15, 15, 15, 13, 15, 15, 15, 14]
private def vectors22 : Erdos23RegularEight.DenseMomentVectors := [  (47405958912, #[19687, 19687, 23504, 19687, 23504, 23504, 19338, (-65570), (-19343), (-19343), (-788), (-19343), (-788), (-788), 37179])]
private theorem ranks22_checked : checkDenseRanks codes22 ranks22 = true := by decide +kernel
private theorem vectors22_checked : vectors22 = Erdos23RegularEight.prepareVectors codes22 rows22 := by decide +kernel
private theorem codes22_checked : rows22.all (fun r => r.2.all fun e => codes22.contains e.1) = true := by decide +kernel
private def source22 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 5) 1246 (by decide) (by decide +kernel) rows22 (denseGramCoeff codes22 vectors22 ranks22) (denseGramCoeff_eq codes22 rows22 vectors22 vectors22_checked (denseGramRows_covered codes22 rows22 codes22_checked) ranks22 ranks22_checked)
def group22 : TaggedGroup 25 8 Facts models :=
  ⟨source22, by decide, by decide, by decide +kernel, auto0, auto0_checked⟩

private def atom23_0 : List (ℕ × ℤ) :=
  [(4, (-30099)), (16, (-19463)), (20, (-12808)), (24, 33438), (32, (-19463)), (36, (-12808)), (40, 33438), (48, (-1209)), (52, (-15322)), (56, 32358), (64, (-19463)), (68, (-12808)), (72, 33438), (80, (-1209)), (84, (-15322)), (88, 32358), (96, (-1209)), (100, (-15322)), (104, 32358), (116, (-15400)), (120, (-4917))]
private def atom23_1 : List (ℕ × ℤ) :=
  [(16, (-57536)), (20, 21539), (24, (-13438)), (32, 27569), (36, (-10320)), (40, 6439), (48, (-14613)), (52, 10214), (56, (-20414)), (64, 29967), (68, (-11218)), (72, 6999), (80, (-13444)), (84, 9396), (88, (-18781)), (96, 28057), (100, (-19610)), (104, 39195)]
private def atom23_2 : List (ℕ × ℤ) :=
  [(16, 12076), (20, 11870), (24, 18593), (32, 19824), (36, 19486), (40, 30522), (48, 44729), (52, 7701), (56, 8067), (64, (-31899)), (68, (-31357)), (72, (-49114)), (80, (-27797)), (84, (-4786)), (88, (-5013)), (96, (-16933)), (100, (-2915)), (104, (-3054))]
private def atom23_3 : List (ℕ × ℤ) :=
  [(4, 19146), (16, 18271), (20, 20886), (24, (-29222)), (32, 18271), (36, 20886), (40, (-29222)), (48, 24002), (52, 7285), (56, (-30747)), (64, 18271), (68, 20886), (72, (-29222)), (80, 24002), (84, 7285), (88, (-30747)), (96, 24002), (100, 7285), (104, (-30747)), (116, (-3237)), (120, (-5233))]
private def rows23 : GramRows := [(274269518960, atom23_0), (215693377380, atom23_1), (193691758748, atom23_2), (898707836512, atom23_3)]
private def codes23 : List ℕ := [4, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 80, 84, 88, 96, 100, 104, 116, 120]
private def ranks23 : Array ℕ := #[21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 1, 21, 21, 21, 2, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 21, 4, 21, 21, 21, 5, 21, 21, 21, 6, 21, 21, 21, 21, 21, 21, 21, 7, 21, 21, 21, 8, 21, 21, 21, 9, 21, 21, 21, 21, 21, 21, 21, 10, 21, 21, 21, 11, 21, 21, 21, 12, 21, 21, 21, 21, 21, 21, 21, 13, 21, 21, 21, 14, 21, 21, 21, 15, 21, 21, 21, 21, 21, 21, 21, 16, 21, 21, 21, 17, 21, 21, 21, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 19, 21, 21, 21, 20]
private def vectors23 : Erdos23RegularEight.DenseMomentVectors := [  (274269518960, #[(-30099), (-19463), (-12808), 33438, (-19463), (-12808), 33438, (-1209), (-15322), 32358, (-19463), (-12808), 33438, (-1209), (-15322), 32358, (-1209), (-15322), 32358, (-15400), (-4917)]),
  (215693377380, #[0, (-57536), 21539, (-13438), 27569, (-10320), 6439, (-14613), 10214, (-20414), 29967, (-11218), 6999, (-13444), 9396, (-18781), 28057, (-19610), 39195, 0, 0]),
  (193691758748, #[0, 12076, 11870, 18593, 19824, 19486, 30522, 44729, 7701, 8067, (-31899), (-31357), (-49114), (-27797), (-4786), (-5013), (-16933), (-2915), (-3054), 0, 0]),
  (898707836512, #[19146, 18271, 20886, (-29222), 18271, 20886, (-29222), 24002, 7285, (-30747), 18271, 20886, (-29222), 24002, 7285, (-30747), 24002, 7285, (-30747), (-3237), (-5233)])]
private theorem ranks23_checked : checkDenseRanks codes23 ranks23 = true := by decide +kernel
private theorem vectors23_checked : vectors23 = Erdos23RegularEight.prepareVectors codes23 rows23 := by decide +kernel
private theorem codes23_checked : rows23.all (fun r => r.2.all fun e => codes23.contains e.1) = true := by decide +kernel
private def source23 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101606 (by decide) (by decide +kernel) rows23 (denseGramCoeff codes23 vectors23 ranks23) (denseGramCoeff_eq codes23 rows23 vectors23 vectors23_checked (denseGramRows_covered codes23 rows23 codes23_checked) ranks23 ranks23_checked)
def group23 : TaggedGroup 25 8 Facts models :=
  ⟨source23, by decide, by decide, by decide +kernel, auto7, auto7_checked⟩

end DegreeFourStarNinetyOne
