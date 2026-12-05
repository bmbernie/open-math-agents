import CheckedCodeRanks
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate100H8SmallGroup10
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (5170196365199791054272, [(0x0, 3730), (0x1, -4375), (0x2, 40461), (0x3, 4645), (0x4, 40461), (0x5, 4645), (0x8, -9261), (0x9, -8267), (0xa, -29332), (0xb, -381), (0x10, -9261), (0x11, -8267), (0x14, -29332), (0x15, -381), (0x18, -6840), (0x19, -23421), (0x22, -898), (0x24, -1113), (0x25, -5281), (0x28, 12094), (0x29, -480), (0x2a, -16467), (0x30, 11681), (0x31, 6226), (0x34, -15823), (0x35, -2991), (0x38, -4561), (0x39, 264), (0x44, -898), (0x48, 11681), (0x49, 6226), (0x4a, -15823), (0x4b, -2991), (0x50, 12094), (0x51, -480), (0x54, -16467), (0x58, -4561), (0x59, 264), (0x88, -7279), (0x8a, -1739), (0x90, 1233), (0x91, 11024), (0x94, -2775), (0x95, 6108), (0x98, -9089), (0xaa, 23481), (0xb0, -2775), (0xb1, 6108), (0xb4, 17592), (0xb5, 11727), (0xb8, 7926), (0x110, -7279), (0x114, -1739), (0x118, -9089), (0x154, 23481), (0x158, 7926), (0x198, -9078)]),
    (216783778395972991104, [(0x2, 16218), (0x3, -7372), (0x4, -16218), (0x5, 7372), (0x8, -9852), (0x9, -4717), (0xa, 5706), (0xb, -11113), (0x10, 9852), (0x11, 4717), (0x14, -5706), (0x15, 11113), (0x22, 28563), (0x28, -24138), (0x29, -25013), (0x2a, -3761), (0x30, 1529), (0x31, -1868), (0x34, 17460), (0x35, -10723), (0x38, -9529), (0x39, -5050), (0x44, -28563), (0x48, -1529), (0x49, 1868), (0x4a, -17460), (0x4b, 10723), (0x50, 24138), (0x51, 25013), (0x54, 3761), (0x58, 9529), (0x59, 5050), (0x88, 6230), (0x8a, 35936), (0x94, -8568), (0x95, 10257), (0x98, -10472), (0xaa, 13880), (0xb0, 8568), (0xb1, -10257), (0xb8, -3987), (0x110, -6230), (0x114, -35936), (0x118, 10472), (0x154, -13880), (0x158, 3987)]),
    (2964180854009499556608, [(0x2, 24045), (0x3, 873), (0x4, -24045), (0x5, -873), (0x8, 8084), (0x9, -6005), (0xa, -19974), (0xb, 4547), (0x10, -8084), (0x11, 6005), (0x14, 19974), (0x15, -4547), (0x22, 6173), (0x28, 21176), (0x29, 639), (0x2a, -7803), (0x30, -13506), (0x31, -21723), (0x34, -1954), (0x35, 17260), (0x38, -8175), (0x39, -31082), (0x44, -6173), (0x48, 13506), (0x49, 21723), (0x4a, 1954), (0x4b, -17260), (0x50, -21176), (0x51, -639), (0x54, 7803), (0x58, 8175), (0x59, 31082), (0x88, 8351), (0x8a, -5107), (0x94, 5759), (0x95, -14682), (0x98, -5248), (0xaa, 30583), (0xb0, -5759), (0xb1, 14682), (0xb8, 7475), (0x110, -8351), (0x114, 5107), (0x118, 5248), (0x154, -30583), (0x158, -7475)]),
    (40852455949499824954368, [(0x2, 3655), (0x3, 9577), (0x4, -3655), (0x5, -9577), (0x8, 15825), (0x9, 10816), (0xa, -8095), (0xb, -5871), (0x10, -15825), (0x11, -10816), (0x14, 8095), (0x15, 5871), (0x22, -6650), (0x28, 29566), (0x29, 3), (0x2a, -18636), (0x30, -4891), (0x31, -8247), (0x34, 2302), (0x35, 1339), (0x38, 21899), (0x39, -12403), (0x44, 6650), (0x48, 4891), (0x49, 8247), (0x4a, -2302), (0x4b, -1339), (0x50, -29566), (0x51, -3), (0x54, 18636), (0x58, -21899), (0x59, 12403), (0x88, 15564), (0x8a, -2206), (0x94, 8549), (0x95, -12352), (0x98, -26085), (0xaa, 6394), (0xb0, -8549), (0xb1, 12352), (0xb8, 35148), (0x110, -15564), (0x114, 2206), (0x118, 26085), (0x154, -6394), (0x158, -35148)]),
    (33247001288866084169472, [(0x0, -38716), (0x1, 13707), (0x2, 6964), (0x3, -4252), (0x4, 6964), (0x5, -4252), (0x8, 8871), (0x9, -9688), (0xa, -10932), (0xb, 14230), (0x10, 8871), (0x11, -9688), (0x14, -10932), (0x15, 14230), (0x18, 8930), (0x19, -15152), (0x22, -2408), (0x24, 6342), (0x25, -51), (0x28, -2799), (0x29, -3125), (0x2a, 5148), (0x30, -2302), (0x31, 2539), (0x34, -13331), (0x35, -1341), (0x38, -8819), (0x39, 21903), (0x44, -2408), (0x48, -2302), (0x49, 2539), (0x4a, -13331), (0x4b, -1341), (0x50, -2799), (0x51, -3125), (0x54, 5148), (0x58, -8819), (0x59, 21903), (0x88, 10341), (0x8a, 5315), (0x90, -8490), (0x91, 478), (0x94, 16851), (0x95, 515), (0x98, -7650), (0xaa, 12656), (0xb0, 16851), (0xb1, 515), (0xb4, 41638), (0xb5, -40816), (0xb8, -14524), (0x110, 10341), (0x114, 5315), (0x118, -7650), (0x154, 12656), (0x158, -14524), (0x198, -8604)]),
    (6175871666064635192064, [(0x2, -11690), (0x3, -10406), (0x4, 11690), (0x5, 10406), (0x8, -27198), (0x9, -652), (0xa, -40215), (0xb, -3787), (0x10, 27198), (0x11, 652), (0x14, 40215), (0x15, 3787), (0x22, 12820), (0x28, -20307), (0x29, 5281), (0x2a, -9480), (0x30, -4879), (0x31, -20764), (0x34, 11448), (0x35, -3656), (0x38, 25339), (0x39, -8635), (0x44, -12820), (0x48, 4879), (0x49, 20764), (0x4a, -11448), (0x4b, 3656), (0x50, 20307), (0x51, -5281), (0x54, 9480), (0x58, -25339), (0x59, 8635), (0x88, -7088), (0x8a, -14738), (0x94, 4397), (0x95, 581), (0x98, -4910), (0xaa, 7087), (0xb0, -4397), (0xb1, -581), (0xb8, 3376), (0x110, 7088), (0x114, 14738), (0x118, 4910), (0x154, -7087), (0x158, -3376)]),
    (7833574679379164705088, [(0x2, 7786), (0x3, -21260), (0x4, -7786), (0x5, 21260), (0x8, 842), (0x9, -15276), (0xa, 29084), (0xb, 5804), (0x10, -842), (0x11, 15276), (0x14, -29084), (0x15, -5804), (0x22, 15738), (0x28, -4203), (0x29, -1632), (0x2a, 13039), (0x30, 1113), (0x31, -833), (0x34, -1932), (0x35, -3417), (0x38, -21870), (0x39, 14276), (0x44, -15738), (0x48, -1113), (0x49, 833), (0x4a, 1932), (0x4b, 3417), (0x50, 4203), (0x51, 1632), (0x54, -13039), (0x58, 21870), (0x59, -14276), (0x88, -5901), (0x8a, 40789), (0x94, -9867), (0x95, -4940), (0x98, 3023), (0xaa, -14500), (0xb0, 9867), (0xb1, 4940), (0xb8, -14021), (0x110, 5901), (0x114, -40789), (0x118, -3023), (0x154, 14500), (0x158, 14021)])
  ]

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 16, 17, 20, 21, 24, 25, 34, 36, 37, 40, 41, 42, 48, 49, 52, 53, 56, 57, 68, 72, 73, 74, 75, 80, 81, 84, 88, 89, 136, 138, 144, 145, 148, 149, 152, 170, 176, 177, 180, 181, 184, 272, 276, 280, 340, 344, 408]

def vectors : DenseMomentVectors := [
    (5170196365199791054272, #[3730, -4375, 40461, 4645, 40461, 4645, -9261, -8267, -29332, -381, -9261, -8267, -29332, -381, -6840, -23421, -898, -1113, -5281, 12094, -480, -16467, 11681, 6226, -15823, -2991, -4561, 264, -898, 11681, 6226, -15823, -2991, 12094, -480, -16467, -4561, 264, -7279, -1739, 1233, 11024, -2775, 6108, -9089, 23481, -2775, 6108, 17592, 11727, 7926, -7279, -1739, -9089, 23481, 7926, -9078]),
    (216783778395972991104, #[0, 0, 16218, -7372, -16218, 7372, -9852, -4717, 5706, -11113, 9852, 4717, -5706, 11113, 0, 0, 28563, 0, 0, -24138, -25013, -3761, 1529, -1868, 17460, -10723, -9529, -5050, -28563, -1529, 1868, -17460, 10723, 24138, 25013, 3761, 9529, 5050, 6230, 35936, 0, 0, -8568, 10257, -10472, 13880, 8568, -10257, 0, 0, -3987, -6230, -35936, 10472, -13880, 3987, 0]),
    (2964180854009499556608, #[0, 0, 24045, 873, -24045, -873, 8084, -6005, -19974, 4547, -8084, 6005, 19974, -4547, 0, 0, 6173, 0, 0, 21176, 639, -7803, -13506, -21723, -1954, 17260, -8175, -31082, -6173, 13506, 21723, 1954, -17260, -21176, -639, 7803, 8175, 31082, 8351, -5107, 0, 0, 5759, -14682, -5248, 30583, -5759, 14682, 0, 0, 7475, -8351, 5107, 5248, -30583, -7475, 0]),
    (40852455949499824954368, #[0, 0, 3655, 9577, -3655, -9577, 15825, 10816, -8095, -5871, -15825, -10816, 8095, 5871, 0, 0, -6650, 0, 0, 29566, 3, -18636, -4891, -8247, 2302, 1339, 21899, -12403, 6650, 4891, 8247, -2302, -1339, -29566, -3, 18636, -21899, 12403, 15564, -2206, 0, 0, 8549, -12352, -26085, 6394, -8549, 12352, 0, 0, 35148, -15564, 2206, 26085, -6394, -35148, 0]),
    (33247001288866084169472, #[-38716, 13707, 6964, -4252, 6964, -4252, 8871, -9688, -10932, 14230, 8871, -9688, -10932, 14230, 8930, -15152, -2408, 6342, -51, -2799, -3125, 5148, -2302, 2539, -13331, -1341, -8819, 21903, -2408, -2302, 2539, -13331, -1341, -2799, -3125, 5148, -8819, 21903, 10341, 5315, -8490, 478, 16851, 515, -7650, 12656, 16851, 515, 41638, -40816, -14524, 10341, 5315, -7650, 12656, -14524, -8604]),
    (6175871666064635192064, #[0, 0, -11690, -10406, 11690, 10406, -27198, -652, -40215, -3787, 27198, 652, 40215, 3787, 0, 0, 12820, 0, 0, -20307, 5281, -9480, -4879, -20764, 11448, -3656, 25339, -8635, -12820, 4879, 20764, -11448, 3656, 20307, -5281, 9480, -25339, 8635, -7088, -14738, 0, 0, 4397, 581, -4910, 7087, -4397, -581, 0, 0, 3376, 7088, 14738, 4910, -7087, -3376, 0]),
    (7833574679379164705088, #[0, 0, 7786, -21260, -7786, 21260, 842, -15276, 29084, 5804, -842, 15276, -29084, -5804, 0, 0, 15738, 0, 0, -4203, -1632, 13039, 1113, -833, -1932, -3417, -21870, 14276, -15738, -1113, 833, 1932, 3417, 4203, 1632, -13039, 21870, -14276, -5901, 40789, 0, 0, -9867, -4940, 3023, -14500, 9867, 4940, 0, 0, -14021, 5901, -40789, -3023, 14500, 14021, 0])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 57, 57, 6, 7, 8, 9, 57, 57, 57, 57, 10, 11, 57, 57, 12, 13, 57, 57, 14, 15, 57, 57, 57, 57, 57, 57, 57, 57, 16, 57, 17, 18, 57, 57, 19, 20, 21, 57, 57, 57, 57, 57, 22, 23, 57, 57, 24, 25, 57, 57, 26, 27, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 28, 57, 57, 57, 29, 30, 31, 32, 57, 57, 57, 57, 33, 34, 57, 57, 35, 57, 57, 57, 36, 37, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 38, 57, 39, 57, 57, 57, 57, 57, 40, 41, 57, 57, 42, 43, 57, 57, 44, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 45, 57, 57, 57, 57, 57, 46, 47, 57, 57, 48, 49, 57, 57, 50, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 51, 57, 57, 57, 52, 57, 57, 57, 53, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 54, 57, 57, 57, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

private theorem rankSourceWindow0 :
    checkIndexWindow (checkRankSource 512 codes ranks) 0 36 = true := by decide +kernel

private theorem rankSourceWindow36 :
    checkIndexWindow (checkRankSource 512 codes ranks) 36 21 = true := by decide +kernel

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
    change i < 57 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 36 rankSourceWindow0 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 36 21 rankSourceWindow36 (by omega) (by omega)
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
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0xd
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate100H8SmallGroup10
