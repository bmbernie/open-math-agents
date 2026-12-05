import DegreeFourStarDenseGram
import DegreeFourStarNinetyOneContext
import DegreeFourStarNinetyOneModels

namespace DegreeFourStarNinetyOne
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def atom26_0 : List (ℕ × ℤ) :=
  [(32, (-45406)), (36, (-44734)), (40, 10427), (48, (-28730)), (56, (-1754)), (64, 45406), (68, 44734), (72, (-10427)), (80, 28730), (88, 1754)]
private def atom26_1 : List (ℕ × ℤ) :=
  [(32, (-51905)), (36, (-23429)), (40, (-28381)), (48, (-16103)), (56, (-26309)), (64, 51905), (68, 23429), (72, 28381), (80, 16103), (88, 26309)]
private def atom26_2 : List (ℕ × ℤ) :=
  [(8, 25165), (18, (-12236)), (24, 27325), (32, 28160), (36, (-44839)), (40, 27101), (48, 12435), (56, (-7985)), (64, 28160), (68, (-44839)), (72, 27101), (80, 12435), (88, (-7985)), (100, 24334), (104, 8875), (112, 11571), (120, 12358)]
private def atom26_3 : List (ℕ × ℤ) :=
  [(8, 36801), (18, (-62316)), (24, (-10309)), (32, 6726), (36, (-1651)), (40, 44572), (48, (-15963)), (56, (-701)), (64, 6726), (68, (-1651)), (72, 44572), (80, (-15963)), (88, (-701)), (100, 1797), (104, 4539), (112, 7184), (120, 868)]
private def rows26 : GramRows := [(531005708340, atom26_0), (190178399892, atom26_1), (65033890080, atom26_2), (779891190288, atom26_3)]
private def codes26 : List ℕ := [8, 18, 24, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 100, 104, 112, 120]
private def ranks26 : Array ℕ := #[17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1, 17, 17, 17, 17, 17, 2, 17, 17, 17, 17, 17, 17, 17, 3, 17, 17, 17, 4, 17, 17, 17, 5, 17, 17, 17, 17, 17, 17, 17, 6, 17, 17, 17, 17, 17, 17, 17, 7, 17, 17, 17, 17, 17, 17, 17, 8, 17, 17, 17, 9, 17, 17, 17, 10, 17, 17, 17, 17, 17, 17, 17, 11, 17, 17, 17, 17, 17, 17, 17, 12, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 17, 17, 17, 14, 17, 17, 17, 17, 17, 17, 17, 15, 17, 17, 17, 17, 17, 17, 17, 16]
private def vectors26 : Erdos23RegularEight.DenseMomentVectors := [  (531005708340, #[0, 0, 0, (-45406), (-44734), 10427, (-28730), (-1754), 45406, 44734, (-10427), 28730, 1754, 0, 0, 0, 0]),
  (190178399892, #[0, 0, 0, (-51905), (-23429), (-28381), (-16103), (-26309), 51905, 23429, 28381, 16103, 26309, 0, 0, 0, 0]),
  (65033890080, #[25165, (-12236), 27325, 28160, (-44839), 27101, 12435, (-7985), 28160, (-44839), 27101, 12435, (-7985), 24334, 8875, 11571, 12358]),
  (779891190288, #[36801, (-62316), (-10309), 6726, (-1651), 44572, (-15963), (-701), 6726, (-1651), 44572, (-15963), (-701), 1797, 4539, 7184, 868])]
private theorem ranks26_checked : checkDenseRanks codes26 ranks26 = true := by decide +kernel
private theorem vectors26_checked : vectors26 = Erdos23RegularEight.prepareVectors codes26 rows26 := by decide +kernel
private theorem codes26_checked : rows26.all (fun r => r.2.all fun e => codes26.contains e.1) = true := by decide +kernel
private def source26 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101752 (by decide) (by decide +kernel) rows26 (denseGramCoeff codes26 vectors26 ranks26) (denseGramCoeff_eq codes26 rows26 vectors26 vectors26_checked (denseGramRows_covered codes26 rows26 codes26_checked) ranks26 ranks26_checked)
def group26 : TaggedGroup 25 8 Facts models :=
  ⟨source26, by decide, by decide, by decide +kernel, auto2, auto2_checked⟩

private def atom27_0 : List (ℕ × ℤ) :=
  [(32, (-48958)), (36, (-44545)), (40, (-16674)), (48, (-16674)), (56, (-7927)), (64, 48958), (68, 44545), (72, 16674), (80, 16674), (88, 7927)]
private def atom27_1 : List (ℕ × ℤ) :=
  [(8, 43602), (16, (-43602)), (40, 20611), (48, (-20611)), (72, 20611), (80, (-20611)), (104, (-47427)), (112, 47427)]
private def atom27_2 : List (ℕ × ℤ) :=
  [(8, 46534), (16, (-46534)), (40, 36403), (48, (-36403)), (72, 36403), (80, (-36403)), (104, 13572), (112, (-13572))]
private def atom27_3 : List (ℕ × ℤ) :=
  [(8, 70660), (16, (-70660)), (40, 512), (48, (-512)), (72, 512), (80, (-512)), (104, 2582), (112, (-2582))]
private def rows27 : GramRows := [(398939767188, atom27_0), (157155817314, atom27_1), (414943585254, atom27_2), (17914165086, atom27_3)]
private def codes27 : List ℕ := [8, 16, 32, 36, 40, 48, 56, 64, 68, 72, 80, 88, 104, 112]
private def ranks27 : Array ℕ := #[14, 14, 14, 14, 14, 14, 14, 14, 0, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 2, 14, 14, 14, 3, 14, 14, 14, 4, 14, 14, 14, 14, 14, 14, 14, 5, 14, 14, 14, 14, 14, 14, 14, 6, 14, 14, 14, 14, 14, 14, 14, 7, 14, 14, 14, 8, 14, 14, 14, 9, 14, 14, 14, 14, 14, 14, 14, 10, 14, 14, 14, 14, 14, 14, 14, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 12, 14, 14, 14, 14, 14, 14, 14, 13]
private def vectors27 : Erdos23RegularEight.DenseMomentVectors := [  (398939767188, #[0, 0, (-48958), (-44545), (-16674), (-16674), (-7927), 48958, 44545, 16674, 16674, 7927, 0, 0]),
  (157155817314, #[43602, (-43602), 0, 0, 20611, (-20611), 0, 0, 0, 20611, (-20611), 0, (-47427), 47427]),
  (414943585254, #[46534, (-46534), 0, 0, 36403, (-36403), 0, 0, 0, 36403, (-36403), 0, 13572, (-13572)]),
  (17914165086, #[70660, (-70660), 0, 0, 512, (-512), 0, 0, 0, 512, (-512), 0, 2582, (-2582)])]
private theorem ranks27_checked : checkDenseRanks codes27 ranks27 = true := by decide +kernel
private theorem vectors27_checked : vectors27 = Erdos23RegularEight.prepareVectors codes27 rows27 := by decide +kernel
private theorem codes27_checked : rows27.all (fun r => r.2.all fun e => codes27.contains e.1) = true := by decide +kernel
private def source27 : RootSuppliedGroup 25 8 Facts :=
  RootSuppliedGroup.ofGramOneWithCoefficient (k := 6) 101880 (by decide) (by decide +kernel) rows27 (denseGramCoeff codes27 vectors27 ranks27) (denseGramCoeff_eq codes27 rows27 vectors27 vectors27_checked (denseGramRows_covered codes27 rows27 codes27_checked) ranks27 ranks27_checked)
def group27 : TaggedGroup 25 8 Facts models :=
  ⟨source27, by decide, by decide, by decide +kernel, auto9, auto9_checked⟩

end DegreeFourStarNinetyOne
