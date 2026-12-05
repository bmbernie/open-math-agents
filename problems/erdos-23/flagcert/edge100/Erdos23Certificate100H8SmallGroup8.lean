import CheckedCodeRanks
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate100H8SmallGroup8
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (818770254808572836352, [(0x4, 23002), (0x5, -10909), (0x8, -3478), (0x9, 1650), (0xc, -25297), (0xd, 11292), (0x10, -19524), (0x11, 9260), (0x14, -4507), (0x15, 2012), (0x18, 29803), (0x19, -13304), (0x24, -23883), (0x25, 17214), (0x28, 3611), (0x29, -2603), (0x2c, 23969), (0x2d, -6194), (0x30, 20271), (0x31, -14611), (0x34, 4270), (0x35, -1103), (0x38, -28240), (0x39, 7298), (0x44, 6572), (0x48, -27495), (0x49, 4246), (0x4c, -14209), (0x50, -4898), (0x51, 756), (0x54, -8800), (0x58, -5441), (0x59, 20251), (0x5c, -352), (0x88, -994), (0x8c, -5429), (0x90, 32393), (0x91, -5002), (0x94, 823), (0x95, -3062), (0x98, 8908), (0x9c, 53), (0xcc, 927), (0xd0, 4618), (0xd1, -17189), (0xd4, -9269), (0xd8, 1402), (0xdc, 14850), (0x110, -5579), (0x114, 5301), (0x118, 14229), (0x11c, 299), (0x154, 165), (0x158, 7867), (0x15c, 2646), (0x198, -1092), (0x19c, -17496)]),
    (2166956030876640233472, [(0x0, 34294), (0x1, 9857), (0x2, -28026), (0x3, 1645), (0x4, -13930), (0x5, 6552), (0x8, -13930), (0x9, 6552), (0xc, 14625), (0xd, 7475), (0x10, -13930), (0x11, 6552), (0x14, 14625), (0x15, 7475), (0x18, 14625), (0x19, 7475), (0x1c, -10923), (0x1d, -10709), (0x22, -3024), (0x24, 3371), (0x25, -4829), (0x28, 3371), (0x29, -4829), (0x2c, 10203), (0x2d, -12395), (0x30, 3371), (0x31, -4829), (0x34, 10203), (0x35, -12395), (0x38, 10203), (0x39, -12395), (0x3c, -15159), (0x3d, 12598), (0x44, 13685), (0x48, -2986), (0x49, -17798), (0x4c, 1431), (0x50, -2986), (0x51, -17798), (0x54, 1431), (0x58, -20138), (0x59, 18350), (0x5c, 1222), (0x88, 13685), (0x8c, 1431), (0x90, -2986), (0x91, -17798), (0x94, -20138), (0x95, 18350), (0x98, 1431), (0x9c, 1222), (0xcc, -5943), (0xd0, -20138), (0xd1, 18350), (0xd4, 12922), (0xd8, 12922), (0xdc, -12332), (0x110, 13685), (0x114, 1431), (0x118, 1431), (0x11c, 1222), (0x154, -5943), (0x158, 12922), (0x15c, -12332), (0x198, -5943), (0x19c, -12332), (0x1dc, 7999)]),
    (2059812460484575587648, [(0x0, 15582), (0x1, 7942), (0x2, -23287), (0x3, -8462), (0x4, -10115), (0x5, 2037), (0x8, -10115), (0x9, 2037), (0xc, 4451), (0xd, 12774), (0x10, -10115), (0x11, 2037), (0x14, 4451), (0x15, 12774), (0x18, 4451), (0x19, 12774), (0x1c, 1540), (0x1d, 3078), (0x22, 46678), (0x24, 6733), (0x25, -637), (0x28, 6733), (0x29, -637), (0x2c, 2052), (0x2d, -18050), (0x30, 6733), (0x31, -637), (0x34, 2052), (0x35, -18050), (0x38, 2052), (0x39, -18050), (0x3c, -8551), (0x3d, -54645), (0x44, -1004), (0x48, -8729), (0x49, -1786), (0x4c, -6554), (0x50, -8729), (0x51, -1786), (0x54, -6554), (0x58, -13544), (0x59, 13975), (0x5c, 1535), (0x88, -1004), (0x8c, -6554), (0x90, -8729), (0x91, -1786), (0x94, -13544), (0x95, 13975), (0x98, -6554), (0x9c, 1535), (0xcc, -6274), (0xd0, -13544), (0xd1, 13975), (0xd4, -2136), (0xd8, -2136), (0xdc, 4464), (0x110, -1004), (0x114, -6554), (0x118, -6554), (0x11c, 1535), (0x154, -6274), (0x158, -2136), (0x15c, 4464), (0x198, -6274), (0x19c, 4464), (0x1dc, -955)]),
    (23391009681481176869376, [(0x4, -4109), (0x5, 9862), (0x8, 1235), (0x9, -2964), (0xc, -17458), (0xd, 2991), (0x10, 2874), (0x11, -6898), (0x14, -7503), (0x15, 1286), (0x18, 24961), (0x19, -4277), (0x24, -38580), (0x25, 36639), (0x28, 11596), (0x29, -11013), (0x2c, 14479), (0x2d, -16280), (0x30, 26984), (0x31, -25626), (0x34, 6222), (0x35, -6996), (0x38, -20701), (0x39, 23276), (0x44, 15721), (0x48, -16548), (0x49, 4904), (0x4c, -11277), (0x50, -7112), (0x51, 2107), (0x54, -4198), (0x58, 8538), (0x59, -7598), (0x5c, 1274), (0x88, -4725), (0x8c, -12757), (0x90, 23660), (0x91, -7011), (0x94, -2566), (0x95, 2284), (0x98, 17409), (0x9c, -383), (0xcc, 9401), (0xd0, -5971), (0xd1, 5314), (0xd4, 3022), (0xd8, -908), (0xdc, 1376), (0x110, -10996), (0x114, -6131), (0x118, 16955), (0x11c, -891), (0x154, 4040), (0x158, -2114), (0x15c, 591), (0x198, -13441), (0x19c, -1967)]),
    (3191100462352542560832, [(0x0, 16984), (0x1, 10934), (0x2, 3875), (0x3, -14516), (0x4, -22865), (0x5, 14192), (0x8, -22865), (0x9, 14192), (0xc, -9535), (0xd, 3838), (0x10, -22865), (0x11, 14192), (0x14, -9535), (0x15, 3838), (0x18, -9535), (0x19, 3838), (0x1c, -6700), (0x1d, 9776), (0x22, 7385), (0x24, 6989), (0x25, -875), (0x28, 6989), (0x29, -875), (0x2c, 24753), (0x2d, -9396), (0x30, 6989), (0x31, -875), (0x34, 24753), (0x35, -9396), (0x38, 24753), (0x39, -9396), (0x3c, 1373), (0x3d, -23801), (0x44, 7560), (0x48, -5146), (0x49, -20791), (0x4c, -1496), (0x50, -5146), (0x51, -20791), (0x54, -1496), (0x58, -18571), (0x59, 11718), (0x5c, -5398), (0x88, 7560), (0x8c, -1496), (0x90, -5146), (0x91, -20791), (0x94, -18571), (0x95, 11718), (0x98, -1496), (0x9c, -5398), (0xcc, -3798), (0xd0, -18571), (0xd1, 11718), (0xd4, 12163), (0xd8, 12163), (0xdc, -9237), (0x110, 7560), (0x114, -1496), (0x118, -1496), (0x11c, -5398), (0x154, -3798), (0x158, 12163), (0x15c, -9237), (0x198, -3798), (0x19c, -9237), (0x1dc, 4824)])
  ]

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 34, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61, 68, 72, 73, 76, 80, 81, 84, 88, 89, 92, 136, 140, 144, 145, 148, 149, 152, 156, 204, 208, 209, 212, 216, 220, 272, 276, 280, 284, 340, 344, 348, 408, 412, 476]

def vectors : DenseMomentVectors := [
    (818770254808572836352, #[0, 0, 0, 0, 23002, -10909, -3478, 1650, -25297, 11292, -19524, 9260, -4507, 2012, 29803, -13304, 0, 0, 0, -23883, 17214, 3611, -2603, 23969, -6194, 20271, -14611, 4270, -1103, -28240, 7298, 0, 0, 6572, -27495, 4246, -14209, -4898, 756, -8800, -5441, 20251, -352, -994, -5429, 32393, -5002, 823, -3062, 8908, 53, 927, 4618, -17189, -9269, 1402, 14850, -5579, 5301, 14229, 299, 165, 7867, 2646, -1092, -17496, 0]),
    (2166956030876640233472, #[34294, 9857, -28026, 1645, -13930, 6552, -13930, 6552, 14625, 7475, -13930, 6552, 14625, 7475, 14625, 7475, -10923, -10709, -3024, 3371, -4829, 3371, -4829, 10203, -12395, 3371, -4829, 10203, -12395, 10203, -12395, -15159, 12598, 13685, -2986, -17798, 1431, -2986, -17798, 1431, -20138, 18350, 1222, 13685, 1431, -2986, -17798, -20138, 18350, 1431, 1222, -5943, -20138, 18350, 12922, 12922, -12332, 13685, 1431, 1431, 1222, -5943, 12922, -12332, -5943, -12332, 7999]),
    (2059812460484575587648, #[15582, 7942, -23287, -8462, -10115, 2037, -10115, 2037, 4451, 12774, -10115, 2037, 4451, 12774, 4451, 12774, 1540, 3078, 46678, 6733, -637, 6733, -637, 2052, -18050, 6733, -637, 2052, -18050, 2052, -18050, -8551, -54645, -1004, -8729, -1786, -6554, -8729, -1786, -6554, -13544, 13975, 1535, -1004, -6554, -8729, -1786, -13544, 13975, -6554, 1535, -6274, -13544, 13975, -2136, -2136, 4464, -1004, -6554, -6554, 1535, -6274, -2136, 4464, -6274, 4464, -955]),
    (23391009681481176869376, #[0, 0, 0, 0, -4109, 9862, 1235, -2964, -17458, 2991, 2874, -6898, -7503, 1286, 24961, -4277, 0, 0, 0, -38580, 36639, 11596, -11013, 14479, -16280, 26984, -25626, 6222, -6996, -20701, 23276, 0, 0, 15721, -16548, 4904, -11277, -7112, 2107, -4198, 8538, -7598, 1274, -4725, -12757, 23660, -7011, -2566, 2284, 17409, -383, 9401, -5971, 5314, 3022, -908, 1376, -10996, -6131, 16955, -891, 4040, -2114, 591, -13441, -1967, 0]),
    (3191100462352542560832, #[16984, 10934, 3875, -14516, -22865, 14192, -22865, 14192, -9535, 3838, -22865, 14192, -9535, 3838, -9535, 3838, -6700, 9776, 7385, 6989, -875, 6989, -875, 24753, -9396, 6989, -875, 24753, -9396, 24753, -9396, 1373, -23801, 7560, -5146, -20791, -1496, -5146, -20791, -1496, -18571, 11718, -5398, 7560, -1496, -5146, -20791, -18571, 11718, -1496, -5398, -3798, -18571, 11718, 12163, 12163, -9237, 7560, -1496, -1496, -5398, -3798, 12163, -9237, -3798, -9237, 4824])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 67, 67, 6, 7, 67, 67, 8, 9, 67, 67, 10, 11, 67, 67, 12, 13, 67, 67, 14, 15, 67, 67, 16, 17, 67, 67, 67, 67, 18, 67, 19, 20, 67, 67, 21, 22, 67, 67, 23, 24, 67, 67, 25, 26, 67, 67, 27, 28, 67, 67, 29, 30, 67, 67, 31, 32, 67, 67, 67, 67, 67, 67, 33, 67, 67, 67, 34, 35, 67, 67, 36, 67, 67, 67, 37, 38, 67, 67, 39, 67, 67, 67, 40, 41, 67, 67, 42, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 43, 67, 67, 67, 44, 67, 67, 67, 45, 46, 67, 67, 47, 48, 67, 67, 49, 67, 67, 67, 50, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 51, 67, 67, 67, 52, 53, 67, 67, 54, 67, 67, 67, 55, 67, 67, 67, 56, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 57, 67, 67, 67, 58, 67, 67, 67, 59, 67, 67, 67, 60, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 61, 67, 67, 67, 62, 67, 67, 67, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 64, 67, 67, 67, 65, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 66, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

private theorem rankSourceWindow0 :
    checkIndexWindow (checkRankSource 512 codes ranks) 0 36 = true := by decide +kernel

private theorem rankSourceWindow36 :
    checkIndexWindow (checkRankSource 512 codes ranks) 36 31 = true := by decide +kernel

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
    change i < 67 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 36 rankSourceWindow0 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 36 31 rankSourceWindow36 (by omega) (by omega)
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
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0xb
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate100H8SmallGroup8
