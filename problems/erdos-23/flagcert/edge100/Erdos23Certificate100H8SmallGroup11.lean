import CheckedCodeRanks
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate100H8SmallGroup11
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (9617413436313502723200, [(0x2, -12674), (0x3, 25241), (0x4, -12674), (0x5, 25241), (0x6, -19732), (0x7, -15119), (0x8, 12674), (0x9, -25241), (0x10, 12674), (0x11, -25241), (0x18, 19732), (0x19, 15119), (0x22, -2948), (0x24, -13116), (0x25, 15179), (0x26, -9793), (0x38, 16902), (0x39, -24081), (0x44, -2948), (0x46, -9793), (0x58, 16902), (0x59, -24081), (0x66, 21068), (0x68, -16902), (0x69, 24081), (0x70, -16902), (0x71, 24081), (0x88, 2948), (0x90, 13116), (0x91, -15179), (0x98, 9793), (0x110, 2948), (0x118, 9793), (0x198, -21068)]),
    (2369225963840293383408, [(0x2, 17862), (0x3, -20187), (0x4, 17862), (0x5, -20187), (0x6, -39193), (0x7, 18920), (0x8, -17862), (0x9, 20187), (0x10, -17862), (0x11, 20187), (0x18, 39193), (0x19, -18920), (0x22, 10179), (0x24, 5599), (0x25, 12584), (0x26, -6997), (0x38, -11189), (0x39, -21072), (0x44, 10179), (0x46, -6997), (0x58, -11189), (0x59, -21072), (0x66, -4426), (0x68, 11189), (0x69, 21072), (0x70, 11189), (0x71, 21072), (0x88, -10179), (0x90, -5599), (0x91, -12584), (0x98, 6997), (0x110, -10179), (0x118, 6997), (0x198, 4426)]),
    (3276943327011204940320, [(0x2, 16021), (0x3, 55), (0x4, 16021), (0x5, 55), (0x6, -35338), (0x7, -6967), (0x8, -16021), (0x9, -55), (0x10, -16021), (0x11, -55), (0x18, 35338), (0x19, 6967), (0x22, 8398), (0x24, -36664), (0x25, 11171), (0x26, -23094), (0x38, -3577), (0x39, -5991), (0x44, 8398), (0x46, -23094), (0x58, -3577), (0x59, -5991), (0x66, 20377), (0x68, 3577), (0x69, 5991), (0x70, 3577), (0x71, 5991), (0x88, -8398), (0x90, 36664), (0x91, -11171), (0x98, 23094), (0x110, -8398), (0x118, 23094), (0x198, -20377)]),
    (802330501343247282384, [(0x0, 23471), (0x1, 3371), (0x2, 5009), (0x3, 1860), (0x4, 5009), (0x5, 1860), (0x6, 8076), (0x7, -20424), (0x8, 5009), (0x9, 1860), (0x10, 5009), (0x11, 1860), (0x18, 8076), (0x19, -20424), (0x22, -2533), (0x24, -28323), (0x25, 6808), (0x26, -8347), (0x28, 15572), (0x29, -13403), (0x30, 15572), (0x31, -13403), (0x38, -12959), (0x39, 26201), (0x44, -2533), (0x46, -8347), (0x48, 15572), (0x49, -13403), (0x50, 15572), (0x51, -13403), (0x58, -12959), (0x59, 26201), (0x66, 5721), (0x68, -12959), (0x69, 26201), (0x70, -12959), (0x71, 26201), (0x78, 11346), (0x79, -32509), (0x88, -2533), (0x90, -28323), (0x91, 6808), (0x98, -8347), (0x110, -2533), (0x118, -8347), (0x198, 5721)]),
    (7214637083770144405872, [(0x2, -5026), (0x3, -6688), (0x4, 5026), (0x5, 6688), (0x8, -7783), (0x9, -10357), (0x10, 7783), (0x11, 10357), (0x22, 17779), (0x26, -15905), (0x28, -35909), (0x29, 4402), (0x30, 7730), (0x31, -947), (0x38, 20624), (0x39, 1996), (0x44, -17779), (0x46, 15905), (0x48, -7730), (0x49, 947), (0x50, 35909), (0x51, -4402), (0x58, -20624), (0x59, -1996), (0x68, 31938), (0x69, 3091), (0x70, -31938), (0x71, -3091), (0x88, 27532), (0x98, -24631), (0x110, -27532), (0x118, 24631)]),
    (9214877697889716574128, [(0x2, 7200), (0x3, 4833), (0x4, 7200), (0x5, 4833), (0x6, 1093), (0x7, 15936), (0x8, -7200), (0x9, -4833), (0x10, -7200), (0x11, -4833), (0x18, -1093), (0x19, -15936), (0x22, 6496), (0x24, -5588), (0x25, 8369), (0x26, 825), (0x38, -34761), (0x39, 30311), (0x44, 6496), (0x46, 825), (0x58, -34761), (0x59, 30311), (0x66, -12382), (0x68, 34761), (0x69, -30311), (0x70, 34761), (0x71, -30311), (0x88, -6496), (0x90, 5588), (0x91, -8369), (0x98, -825), (0x110, -6496), (0x118, -825), (0x198, 12382)]),
    (1868767825960942532208, [(0x2, 305), (0x3, 13236), (0x4, 305), (0x5, 13236), (0x6, 22233), (0x7, -31219), (0x8, -305), (0x9, -13236), (0x10, -305), (0x11, -13236), (0x18, -22233), (0x19, 31219), (0x22, 2039), (0x24, 27415), (0x25, -773), (0x26, 10522), (0x38, 8363), (0x39, -32083), (0x44, 2039), (0x46, 10522), (0x58, 8363), (0x59, -32083), (0x66, 107), (0x68, -8363), (0x69, 32083), (0x70, -8363), (0x71, 32083), (0x88, -2039), (0x90, -27415), (0x91, 773), (0x98, -10522), (0x110, -2039), (0x118, -10522), (0x198, -107)]),
    (2240137534606799571216, [(0x0, 8638), (0x1, -29239), (0x2, -9540), (0x3, 18264), (0x4, -9540), (0x5, 18264), (0x6, 31821), (0x7, -18902), (0x8, -9540), (0x9, 18264), (0x10, -9540), (0x11, 18264), (0x18, 31821), (0x19, -18902), (0x22, -14176), (0x24, -6816), (0x25, 10239), (0x26, 4024), (0x28, 3472), (0x29, 4562), (0x30, 3472), (0x31, 4562), (0x38, -2726), (0x39, 2557), (0x44, -14176), (0x46, 4024), (0x48, 3472), (0x49, 4562), (0x50, 3472), (0x51, 4562), (0x58, -2726), (0x59, 2557), (0x66, 12189), (0x68, -2726), (0x69, 2557), (0x70, -2726), (0x71, 2557), (0x78, -12412), (0x79, -53128), (0x88, -14176), (0x90, -6816), (0x91, 10239), (0x98, 4024), (0x110, -14176), (0x118, 4024), (0x198, 12189)])
  ]

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 24, 25, 34, 36, 37, 38, 40, 41, 48, 49, 56, 57, 68, 70, 72, 73, 80, 81, 88, 89, 102, 104, 105, 112, 113, 120, 121, 136, 144, 145, 152, 272, 280, 408]

def vectors : DenseMomentVectors := [
    (9617413436313502723200, #[0, 0, -12674, 25241, -12674, 25241, -19732, -15119, 12674, -25241, 12674, -25241, 19732, 15119, -2948, -13116, 15179, -9793, 0, 0, 0, 0, 16902, -24081, -2948, -9793, 0, 0, 0, 0, 16902, -24081, 21068, -16902, 24081, -16902, 24081, 0, 0, 2948, 13116, -15179, 9793, 2948, 9793, -21068]),
    (2369225963840293383408, #[0, 0, 17862, -20187, 17862, -20187, -39193, 18920, -17862, 20187, -17862, 20187, 39193, -18920, 10179, 5599, 12584, -6997, 0, 0, 0, 0, -11189, -21072, 10179, -6997, 0, 0, 0, 0, -11189, -21072, -4426, 11189, 21072, 11189, 21072, 0, 0, -10179, -5599, -12584, 6997, -10179, 6997, 4426]),
    (3276943327011204940320, #[0, 0, 16021, 55, 16021, 55, -35338, -6967, -16021, -55, -16021, -55, 35338, 6967, 8398, -36664, 11171, -23094, 0, 0, 0, 0, -3577, -5991, 8398, -23094, 0, 0, 0, 0, -3577, -5991, 20377, 3577, 5991, 3577, 5991, 0, 0, -8398, 36664, -11171, 23094, -8398, 23094, -20377]),
    (802330501343247282384, #[23471, 3371, 5009, 1860, 5009, 1860, 8076, -20424, 5009, 1860, 5009, 1860, 8076, -20424, -2533, -28323, 6808, -8347, 15572, -13403, 15572, -13403, -12959, 26201, -2533, -8347, 15572, -13403, 15572, -13403, -12959, 26201, 5721, -12959, 26201, -12959, 26201, 11346, -32509, -2533, -28323, 6808, -8347, -2533, -8347, 5721]),
    (7214637083770144405872, #[0, 0, -5026, -6688, 5026, 6688, 0, 0, -7783, -10357, 7783, 10357, 0, 0, 17779, 0, 0, -15905, -35909, 4402, 7730, -947, 20624, 1996, -17779, 15905, -7730, 947, 35909, -4402, -20624, -1996, 0, 31938, 3091, -31938, -3091, 0, 0, 27532, 0, 0, -24631, -27532, 24631, 0]),
    (9214877697889716574128, #[0, 0, 7200, 4833, 7200, 4833, 1093, 15936, -7200, -4833, -7200, -4833, -1093, -15936, 6496, -5588, 8369, 825, 0, 0, 0, 0, -34761, 30311, 6496, 825, 0, 0, 0, 0, -34761, 30311, -12382, 34761, -30311, 34761, -30311, 0, 0, -6496, 5588, -8369, -825, -6496, -825, 12382]),
    (1868767825960942532208, #[0, 0, 305, 13236, 305, 13236, 22233, -31219, -305, -13236, -305, -13236, -22233, 31219, 2039, 27415, -773, 10522, 0, 0, 0, 0, 8363, -32083, 2039, 10522, 0, 0, 0, 0, 8363, -32083, 107, -8363, 32083, -8363, 32083, 0, 0, -2039, -27415, 773, -10522, -2039, -10522, -107]),
    (2240137534606799571216, #[8638, -29239, -9540, 18264, -9540, 18264, 31821, -18902, -9540, 18264, -9540, 18264, 31821, -18902, -14176, -6816, 10239, 4024, 3472, 4562, 3472, 4562, -2726, 2557, -14176, 4024, 3472, 4562, 3472, 4562, -2726, 2557, 12189, -2726, 2557, -2726, 2557, -12412, -53128, -14176, -6816, 10239, 4024, -14176, 4024, 12189])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 46, 46, 46, 46, 46, 46, 10, 11, 46, 46, 46, 46, 46, 46, 12, 13, 46, 46, 46, 46, 46, 46, 46, 46, 14, 46, 15, 16, 17, 46, 18, 19, 46, 46, 46, 46, 46, 46, 20, 21, 46, 46, 46, 46, 46, 46, 22, 23, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 24, 46, 25, 46, 26, 27, 46, 46, 46, 46, 46, 46, 28, 29, 46, 46, 46, 46, 46, 46, 30, 31, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 32, 46, 33, 34, 46, 46, 46, 46, 46, 46, 35, 36, 46, 46, 46, 46, 46, 46, 37, 38, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 39, 46, 46, 46, 46, 46, 46, 46, 40, 41, 46, 46, 46, 46, 46, 46, 42, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 43, 46, 46, 46, 46, 46, 46, 46, 44, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

private theorem rankSourceWindow0 :
    checkIndexWindow (checkRankSource 512 codes ranks) 0 36 = true := by decide +kernel

private theorem rankSourceWindow36 :
    checkIndexWindow (checkRankSource 512 codes ranks) 36 10 = true := by decide +kernel

private theorem rankTargetWindow0 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 0 36 = true := by decide +kernel

private theorem rankTargetWindow36 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 36 36 = true := by decide +kernel

private theorem rankTargetWindow72 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 72 36 = true := by decide +kernel

private theorem rankTargetWindow108 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 108 36 = true := by decide +kernel

private theorem rankTargetWindow144 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 144 36 = true := by decide +kernel

private theorem rankTargetWindow180 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 180 36 = true := by decide +kernel

private theorem rankTargetWindow216 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 216 36 = true := by decide +kernel

private theorem rankTargetWindow252 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 252 36 = true := by decide +kernel

private theorem rankTargetWindow288 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 288 36 = true := by decide +kernel

private theorem rankTargetWindow324 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 324 36 = true := by decide +kernel

private theorem rankTargetWindow360 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 360 36 = true := by decide +kernel

private theorem rankTargetWindow396 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 396 36 = true := by decide +kernel

private theorem rankTargetWindow432 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 432 36 = true := by decide +kernel

private theorem rankTargetWindow468 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 468 36 = true := by decide +kernel

private theorem rankTargetWindow504 :
    checkIndexWindow (checkRankTarget 512 codes ranks) 504 8 = true := by decide +kernel

private theorem rankOK : checkCodeRanks 512 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 46 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 36 rankSourceWindow0 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 36 10 rankSourceWindow36 (by omega) (by omega)
  · intro i hi
    change i < 512 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 0 36 rankTargetWindow0 (by omega) (by omega)
    by_cases inWindow36 : i < 72
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 36 36 rankTargetWindow36 (by omega) (by omega)
    by_cases inWindow72 : i < 108
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 72 36 rankTargetWindow72 (by omega) (by omega)
    by_cases inWindow108 : i < 144
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 108 36 rankTargetWindow108 (by omega) (by omega)
    by_cases inWindow144 : i < 180
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 144 36 rankTargetWindow144 (by omega) (by omega)
    by_cases inWindow180 : i < 216
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 180 36 rankTargetWindow180 (by omega) (by omega)
    by_cases inWindow216 : i < 252
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 216 36 rankTargetWindow216 (by omega) (by omega)
    by_cases inWindow252 : i < 288
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 252 36 rankTargetWindow252 (by omega) (by omega)
    by_cases inWindow288 : i < 324
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 288 36 rankTargetWindow288 (by omega) (by omega)
    by_cases inWindow324 : i < 360
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 324 36 rankTargetWindow324 (by omega) (by omega)
    by_cases inWindow360 : i < 396
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 360 36 rankTargetWindow360 (by omega) (by omega)
    by_cases inWindow396 : i < 432
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 396 36 rankTargetWindow396 (by omega) (by omega)
    by_cases inWindow432 : i < 468
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 432 36 rankTargetWindow432 (by omega) (by omega)
    by_cases inWindow468 : i < 504
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 468 36 rankTargetWindow468 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 504 8 rankTargetWindow504 (by omega) (by omega)

theorem ranksCorrect (i : Fin 512) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq 512 codes ranks rankOK i

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0x1e
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate100H8SmallGroup11
