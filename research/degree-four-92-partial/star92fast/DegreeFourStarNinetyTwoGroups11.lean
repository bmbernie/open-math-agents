import DegreeFourStarGramSquare
import DegreeFourStarDenseGram
import DegreeFourStarNinetyTwoContext
import DegreeFourStarNinetyTwoModels

namespace DegreeFourStarNinetyTwo
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def atom22_0 : List (ℕ × ℤ) :=
  [(4, 19687), (8, 19687), (12, 23504), (16, 19687), (20, 23504), (24, 23504), (28, 19338), (34, (-65570)), (36, (-19343)), (40, (-19343)), (44, (-788)), (48, (-19343)), (52, (-788)), (56, (-788)), (60, 37179)]
private def rows22 : GramRows := [(405055280232, atom22_0)]
private def codes22 : List ℕ := [4, 8, 12, 16, 20, 24, 28, 34, 36, 40, 44, 48, 52, 56, 60]
private def ranks22 : Array ℕ := #[15, 15, 15, 15, 0, 15, 15, 15, 1, 15, 15, 15, 2, 15, 15, 15, 3, 15, 15, 15, 4, 15, 15, 15, 5, 15, 15, 15, 6, 15, 15, 15, 15, 15, 7, 15, 8, 15, 15, 15, 9, 15, 15, 15, 10, 15, 15, 15, 11, 15, 15, 15, 12, 15, 15, 15, 13, 15, 15, 15, 14]
private def vectors22 : Erdos23RegularEight.DenseMomentVectors := [  (405055280232, #[19687, 19687, 23504, 19687, 23504, 23504, 19338, (-65570), (-19343), (-19343), (-788), (-19343), (-788), (-788), 37179])]
private theorem ranks22_checked : checkDenseRanks codes22 ranks22 = true := by decide +kernel
private theorem vectors22_checked : vectors22 = Erdos23RegularEight.prepareVectors codes22 rows22 := by decide +kernel
private theorem codes22_checked : rows22.all (fun r => r.2.all fun e => codes22.contains e.1) = true := by decide +kernel
private def source22 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 5) 1246 (by decide) (by decide +kernel) rows22 (denseGramCoeff codes22 vectors22 ranks22) (denseGramCoeff_eq codes22 rows22 vectors22 vectors22_checked (denseGramRows_covered codes22 rows22 codes22_checked) ranks22 ranks22_checked)
def group22 : TaggedGroup 25 8 Facts models :=
  ⟨source22, by decide, by decide, by decide +kernel, auto3, auto3_checked⟩

private def atom23_0 : List (ℕ × ℤ) :=
  [(4, (-30099)), (16, (-19463)), (20, (-12808)), (24, 33438), (32, (-19463)), (36, (-12808)), (40, 33438), (48, (-1209)), (52, (-15322)), (56, 32358), (64, (-19463)), (68, (-12808)), (72, 33438), (80, (-1209)), (84, (-15322)), (88, 32358), (96, (-1209)), (100, (-15322)), (104, 32358), (116, (-15400)), (120, (-4917))]
private def atom23_1 : List (ℕ × ℤ) :=
  [(16, 12076), (20, 11870), (24, 18593), (32, 19824), (36, 19486), (40, 30522), (48, 44729), (52, 7701), (56, 8067), (64, (-31899)), (68, (-31357)), (72, (-49114)), (80, (-27797)), (84, (-4786)), (88, (-5013)), (96, (-16933)), (100, (-2915)), (104, (-3054))]
private def atom23_2 : List (ℕ × ℤ) :=
  [(4, 19146), (16, 18271), (20, 20886), (24, (-29222)), (32, 18271), (36, 20886), (40, (-29222)), (48, 24002), (52, 7285), (56, (-30747)), (64, 18271), (68, 20886), (72, (-29222)), (80, 24002), (84, 7285), (88, (-30747)), (96, 24002), (100, 7285), (104, (-30747)), (116, (-3237)), (120, (-5233))]
private def rows23 : GramRows := [(1516069603912, atom23_0), (768291763552, atom23_1), (4087144597868, atom23_2)]
private def codes23 : List ℕ := [4, 16, 20, 24, 32, 36, 40, 48, 52, 56, 64, 68, 72, 80, 84, 88, 96, 100, 104, 116, 120]
private def ranks23 : Array ℕ := #[21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 1, 21, 21, 21, 2, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 21, 4, 21, 21, 21, 5, 21, 21, 21, 6, 21, 21, 21, 21, 21, 21, 21, 7, 21, 21, 21, 8, 21, 21, 21, 9, 21, 21, 21, 21, 21, 21, 21, 10, 21, 21, 21, 11, 21, 21, 21, 12, 21, 21, 21, 21, 21, 21, 21, 13, 21, 21, 21, 14, 21, 21, 21, 15, 21, 21, 21, 21, 21, 21, 21, 16, 21, 21, 21, 17, 21, 21, 21, 18, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 19, 21, 21, 21, 20]
private def vectors23 : Erdos23RegularEight.DenseMomentVectors := [  (1516069603912, #[(-30099), (-19463), (-12808), 33438, (-19463), (-12808), 33438, (-1209), (-15322), 32358, (-19463), (-12808), 33438, (-1209), (-15322), 32358, (-1209), (-15322), 32358, (-15400), (-4917)]),
  (768291763552, #[0, 12076, 11870, 18593, 19824, 19486, 30522, 44729, 7701, 8067, (-31899), (-31357), (-49114), (-27797), (-4786), (-5013), (-16933), (-2915), (-3054), 0, 0]),
  (4087144597868, #[19146, 18271, 20886, (-29222), 18271, 20886, (-29222), 24002, 7285, (-30747), 18271, 20886, (-29222), 24002, 7285, (-30747), 24002, 7285, (-30747), (-3237), (-5233)])]
private theorem ranks23_checked : checkDenseRanks codes23 ranks23 = true := by decide +kernel
private theorem vectors23_checked : vectors23 = Erdos23RegularEight.prepareVectors codes23 rows23 := by decide +kernel
private theorem codes23_checked : rows23.all (fun r => r.2.all fun e => codes23.contains e.1) = true := by decide +kernel
private def source23 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101606 (by decide) (by decide +kernel) rows23 (denseGramCoeff codes23 vectors23 ranks23) (denseGramCoeff_eq codes23 rows23 vectors23 vectors23_checked (denseGramRows_covered codes23 rows23 codes23_checked) ranks23 ranks23_checked)
def group23 : TaggedGroup 25 8 Facts models :=
  ⟨source23, by decide, by decide, by decide +kernel, auto4, auto4_checked⟩

private def domain22 : List ℕ := [4, 8, 12, 16, 20, 24, 28, 34, 36, 40, 44, 48, 52, 56, 60]
private def rankOf22 (a : ℕ) := ranks22[a]?.getD codes22.length
private def orbitRanks22 : List (List (ℕ × ℕ)) := [
  [(0, 3), (1, 1), (2, 5), (3, 0), (4, 4), (5, 2), (6, 6), (7, 7), (8, 11), (9, 9), (10, 13), (11, 8), (12, 12), (13, 10), (14, 14)],
  [(0, 3), (1, 0), (2, 4), (3, 1), (4, 5), (5, 2), (6, 6), (7, 7), (8, 11), (9, 8), (10, 12), (11, 9), (12, 13), (13, 10), (14, 14)],
  [(0, 1), (1, 3), (2, 5), (3, 0), (4, 2), (5, 4), (6, 6), (7, 7), (8, 9), (9, 11), (10, 13), (11, 8), (12, 10), (13, 12), (14, 14)],
  [(0, 0), (1, 3), (2, 4), (3, 1), (4, 2), (5, 5), (6, 6), (7, 7), (8, 8), (9, 11), (10, 12), (11, 9), (12, 10), (13, 13), (14, 14)],
  [(0, 1), (1, 0), (2, 2), (3, 3), (4, 5), (5, 4), (6, 6), (7, 7), (8, 9), (9, 8), (10, 10), (11, 11), (12, 13), (13, 12), (14, 14)],
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14)]]
private theorem orbitRanks22_ok : orbitRanks22 = oneOrbitRanks domain22 rankOf22 auto3 := by decide +kernel
private theorem rankSigns22_ok : checkRankSigns orbitRanks22 vectors22 = true := by decide +kernel
private theorem domain22_ok : checkOneOrbitSigns domain22 vectors22 rankOf22 auto3 = true :=
  checkOneOrbitSigns_of_ranks domain22 vectors22 rankOf22 auto3 orbitRanks22 orbitRanks22_ok rankSigns22_ok
def orbitGroup22 : OrbitTaggedGroup 25 8 Facts models :=
  OrbitTaggedGroup.ofSignedGramOne (k := 5) group22 1246 (by decide) (by decide +kernel) rows22
    vectors22 rankOf22 (denseGramCoeff_eq codes22 rows22 vectors22 vectors22_checked (denseGramRows_covered codes22 rows22 codes22_checked) ranks22 ranks22_checked) rfl auto3 auto3_checked domain22 domain22_ok
def orbitGroup23 : OrbitTaggedGroup 25 8 Facts models := .ofTagged group23
end DegreeFourStarNinetyTwo
