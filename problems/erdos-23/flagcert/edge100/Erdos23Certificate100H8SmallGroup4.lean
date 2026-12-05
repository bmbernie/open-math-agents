import CheckedCodeRanks
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate100H8SmallGroup4
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def rows : MomentBlockRows := [
    (3655813465770654919104, [(0x0, 2305), (0x1, -19801), (0x2, 4746), (0x3, -8367), (0x4, 4746), (0x5, -8367), (0x6, -11039), (0x7, 5546), (0x8, 4746), (0x9, -8367), (0xa, -11039), (0xb, 5546), (0xc, -11039), (0xd, 5546), (0xe, -5549), (0xf, 11052), (0x10, 4746), (0x11, -8367), (0x12, -11039), (0x13, 5546), (0x14, -11039), (0x15, 5546), (0x16, -5549), (0x17, 11052), (0x18, -11039), (0x19, 5546), (0x1a, -5549), (0x1b, 11052), (0x1c, -5549), (0x1d, 11052), (0x1e, 24589), (0x1f, -4128), (0x22, -15292), (0x24, 2120), (0x25, 1808), (0x26, 5513), (0x28, 2120), (0x29, 1808), (0x2a, 5513), (0x2c, 948), (0x2d, -4033), (0x2e, -1788), (0x30, 2120), (0x31, 1808), (0x32, 5513), (0x34, 948), (0x35, -4033), (0x36, -1788), (0x38, 948), (0x39, -4033), (0x3a, -1788), (0x3c, 15194), (0x3d, 1703), (0x3e, 12551), (0x44, -15292), (0x46, 5513), (0x48, 2120), (0x49, 1808), (0x4a, 948), (0x4b, -4033), (0x4c, 5513), (0x4e, -1788), (0x50, 2120), (0x51, 1808), (0x52, 948), (0x53, -4033), (0x54, 5513), (0x56, -1788), (0x58, 948), (0x59, -4033), (0x5a, 15194), (0x5b, 1703), (0x5c, -1788), (0x5e, 12551), (0x66, -6166), (0x68, 948), (0x69, -4033), (0x6a, -4882), (0x6c, -4882), (0x6e, 7245), (0x70, 948), (0x71, -4033), (0x72, -4882), (0x74, -4882), (0x76, 7245), (0x78, 8214), (0x79, -3226), (0x7a, -11005), (0x7c, -11005), (0x7e, 10651), (0x88, -15292), (0x8a, 5513), (0x8c, 5513), (0x8e, -1788), (0x90, 2120), (0x91, 1808), (0x92, 948), (0x93, -4033), (0x94, 948), (0x95, -4033), (0x96, 15194), (0x97, 1703), (0x98, 5513), (0x9a, -1788), (0x9c, -1788), (0x9e, 12551), (0xaa, -6166), (0xac, -4882), (0xae, 7245), (0xb0, 948), (0xb1, -4033), (0xb2, -4882), (0xb4, 8214), (0xb5, -3226), (0xb6, -11005), (0xb8, -4882), (0xba, 7245), (0xbc, -11005), (0xbe, 10651), (0xcc, -6166), (0xce, 7245), (0xd0, 948), (0xd1, -4033), (0xd2, 8214), (0xd3, -3226), (0xd4, -4882), (0xd6, -11005), (0xd8, -4882), (0xda, -11005), (0xdc, 7245), (0xde, 10651), (0xee, 4857), (0xf0, 15194), (0xf1, 1703), (0xf2, -11005), (0xf4, -11005), (0xf6, -5478), (0xf8, -11005), (0xfa, -5478), (0xfc, -5478), (0xfe, -5132), (0x110, -15292), (0x112, 5513), (0x114, 5513), (0x116, -1788), (0x118, 5513), (0x11a, -1788), (0x11c, -1788), (0x11e, 12551), (0x132, -6166), (0x134, -4882), (0x136, 7245), (0x138, -4882), (0x13a, 7245), (0x13c, -11005), (0x13e, 10651), (0x154, -6166), (0x156, 7245), (0x158, -4882), (0x15a, -11005), (0x15c, 7245), (0x15e, 10651), (0x176, 4857), (0x178, -11005), (0x17a, -5478), (0x17c, -5478), (0x17e, -5132), (0x198, -6166), (0x19a, 7245), (0x19c, 7245), (0x19e, 10651), (0x1ba, 4857), (0x1bc, -5478), (0x1be, -5132), (0x1dc, 4857), (0x1de, -5132), (0x1fe, 6003)]),
    (1616254586342561301840, [(0x0, 18113), (0x1, -32276), (0x2, 8188), (0x3, -19445), (0x4, 8188), (0x5, -19445), (0x6, -7284), (0x7, 7626), (0x8, 8188), (0x9, -19445), (0xa, -7284), (0xb, 7626), (0xc, -7284), (0xd, 7626), (0xe, 2117), (0xf, -3452), (0x10, 8188), (0x11, -19445), (0x12, -7284), (0x13, 7626), (0x14, -7284), (0x15, 7626), (0x16, 2117), (0x17, -3452), (0x18, -7284), (0x19, 7626), (0x1a, 2117), (0x1b, -3452), (0x1c, 2117), (0x1d, -3452), (0x1e, 18509), (0x1f, -12432), (0x22, -18138), (0x24, -5576), (0x25, 1318), (0x26, -1130), (0x28, -5576), (0x29, 1318), (0x2a, -1130), (0x2c, 7132), (0x2d, 4788), (0x2e, 2032), (0x30, -5576), (0x31, 1318), (0x32, -1130), (0x34, 7132), (0x35, 4788), (0x36, 2032), (0x38, 7132), (0x39, 4788), (0x3a, 2032), (0x3c, 2961), (0x3d, 5312), (0x3e, 7321), (0x44, -18138), (0x46, -1130), (0x48, -5576), (0x49, 1318), (0x4a, 7132), (0x4b, 4788), (0x4c, -1130), (0x4e, 2032), (0x50, -5576), (0x51, 1318), (0x52, 7132), (0x53, 4788), (0x54, -1130), (0x56, 2032), (0x58, 7132), (0x59, 4788), (0x5a, 2961), (0x5b, 5312), (0x5c, 2032), (0x5e, 7321), (0x66, 6980), (0x68, 7132), (0x69, 4788), (0x6a, -1936), (0x6c, -1936), (0x6e, -1293), (0x70, 7132), (0x71, 4788), (0x72, -1936), (0x74, -1936), (0x76, -1293), (0x78, -13045), (0x79, -6037), (0x7a, -6776), (0x7c, -6776), (0x7e, 5973), (0x88, -18138), (0x8a, -1130), (0x8c, -1130), (0x8e, 2032), (0x90, -5576), (0x91, 1318), (0x92, 7132), (0x93, 4788), (0x94, 7132), (0x95, 4788), (0x96, 2961), (0x97, 5312), (0x98, -1130), (0x9a, 2032), (0x9c, 2032), (0x9e, 7321), (0xaa, 6980), (0xac, -1936), (0xae, -1293), (0xb0, 7132), (0xb1, 4788), (0xb2, -1936), (0xb4, -13045), (0xb5, -6037), (0xb6, -6776), (0xb8, -1936), (0xba, -1293), (0xbc, -6776), (0xbe, 5973), (0xcc, 6980), (0xce, -1293), (0xd0, 7132), (0xd1, 4788), (0xd2, -13045), (0xd3, -6037), (0xd4, -1936), (0xd6, -6776), (0xd8, -1936), (0xda, -6776), (0xdc, -1293), (0xde, 5973), (0xee, 6123), (0xf0, 2961), (0xf1, 5312), (0xf2, -6776), (0xf4, -6776), (0xf6, -4414), (0xf8, -6776), (0xfa, -4414), (0xfc, -4414), (0xfe, 7465), (0x110, -18138), (0x112, -1130), (0x114, -1130), (0x116, 2032), (0x118, -1130), (0x11a, 2032), (0x11c, 2032), (0x11e, 7321), (0x132, 6980), (0x134, -1936), (0x136, -1293), (0x138, -1936), (0x13a, -1293), (0x13c, -6776), (0x13e, 5973), (0x154, 6980), (0x156, -1293), (0x158, -1936), (0x15a, -6776), (0x15c, -1293), (0x15e, 5973), (0x176, 6123), (0x178, -6776), (0x17a, -4414), (0x17c, -4414), (0x17e, 7465), (0x198, 6980), (0x19a, -1293), (0x19c, -1293), (0x19e, 5973), (0x1ba, 6123), (0x1bc, -4414), (0x1be, 7465), (0x1dc, 6123), (0x1de, 7465), (0x1fe, -23705)])
  ]

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 68, 70, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 94, 102, 104, 105, 106, 108, 110, 112, 113, 114, 116, 118, 120, 121, 122, 124, 126, 136, 138, 140, 142, 144, 145, 146, 147, 148, 149, 150, 151, 152, 154, 156, 158, 170, 172, 174, 176, 177, 178, 180, 181, 182, 184, 186, 188, 190, 204, 206, 208, 209, 210, 211, 212, 214, 216, 218, 220, 222, 238, 240, 241, 242, 244, 246, 248, 250, 252, 254, 272, 274, 276, 278, 280, 282, 284, 286, 306, 308, 310, 312, 314, 316, 318, 340, 342, 344, 346, 348, 350, 374, 376, 378, 380, 382, 408, 410, 412, 414, 442, 444, 446, 476, 478, 510]

def vectors : DenseMomentVectors := [
    (3655813465770654919104, #[2305, -19801, 4746, -8367, 4746, -8367, -11039, 5546, 4746, -8367, -11039, 5546, -11039, 5546, -5549, 11052, 4746, -8367, -11039, 5546, -11039, 5546, -5549, 11052, -11039, 5546, -5549, 11052, -5549, 11052, 24589, -4128, -15292, 2120, 1808, 5513, 2120, 1808, 5513, 948, -4033, -1788, 2120, 1808, 5513, 948, -4033, -1788, 948, -4033, -1788, 15194, 1703, 12551, -15292, 5513, 2120, 1808, 948, -4033, 5513, -1788, 2120, 1808, 948, -4033, 5513, -1788, 948, -4033, 15194, 1703, -1788, 12551, -6166, 948, -4033, -4882, -4882, 7245, 948, -4033, -4882, -4882, 7245, 8214, -3226, -11005, -11005, 10651, -15292, 5513, 5513, -1788, 2120, 1808, 948, -4033, 948, -4033, 15194, 1703, 5513, -1788, -1788, 12551, -6166, -4882, 7245, 948, -4033, -4882, 8214, -3226, -11005, -4882, 7245, -11005, 10651, -6166, 7245, 948, -4033, 8214, -3226, -4882, -11005, -4882, -11005, 7245, 10651, 4857, 15194, 1703, -11005, -11005, -5478, -11005, -5478, -5478, -5132, -15292, 5513, 5513, -1788, 5513, -1788, -1788, 12551, -6166, -4882, 7245, -4882, 7245, -11005, 10651, -6166, 7245, -4882, -11005, 7245, 10651, 4857, -11005, -5478, -5478, -5132, -6166, 7245, 7245, 10651, 4857, -5478, -5132, 4857, -5132, 6003]),
    (1616254586342561301840, #[18113, -32276, 8188, -19445, 8188, -19445, -7284, 7626, 8188, -19445, -7284, 7626, -7284, 7626, 2117, -3452, 8188, -19445, -7284, 7626, -7284, 7626, 2117, -3452, -7284, 7626, 2117, -3452, 2117, -3452, 18509, -12432, -18138, -5576, 1318, -1130, -5576, 1318, -1130, 7132, 4788, 2032, -5576, 1318, -1130, 7132, 4788, 2032, 7132, 4788, 2032, 2961, 5312, 7321, -18138, -1130, -5576, 1318, 7132, 4788, -1130, 2032, -5576, 1318, 7132, 4788, -1130, 2032, 7132, 4788, 2961, 5312, 2032, 7321, 6980, 7132, 4788, -1936, -1936, -1293, 7132, 4788, -1936, -1936, -1293, -13045, -6037, -6776, -6776, 5973, -18138, -1130, -1130, 2032, -5576, 1318, 7132, 4788, 7132, 4788, 2961, 5312, -1130, 2032, 2032, 7321, 6980, -1936, -1293, 7132, 4788, -1936, -13045, -6037, -6776, -1936, -1293, -6776, 5973, 6980, -1293, 7132, 4788, -13045, -6037, -1936, -6776, -1936, -6776, -1293, 5973, 6123, 2961, 5312, -6776, -6776, -4414, -6776, -4414, -4414, 7465, -18138, -1130, -1130, 2032, -1130, 2032, 2032, 7321, 6980, -1936, -1293, -1936, -1293, -6776, 5973, 6980, -1293, -1936, -6776, -1293, 5973, 6123, -6776, -4414, -4414, 7465, 6980, -1293, -1293, 5973, 6123, -4414, 7465, 6123, 7465, -23705])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 177, 177, 32, 177, 33, 34, 35, 177, 36, 37, 38, 177, 39, 40, 41, 177, 42, 43, 44, 177, 45, 46, 47, 177, 48, 49, 50, 177, 51, 52, 53, 177, 177, 177, 177, 177, 54, 177, 55, 177, 56, 57, 58, 59, 60, 177, 61, 177, 62, 63, 64, 65, 66, 177, 67, 177, 68, 69, 70, 71, 72, 177, 73, 177, 177, 177, 177, 177, 177, 177, 74, 177, 75, 76, 77, 177, 78, 177, 79, 177, 80, 81, 82, 177, 83, 177, 84, 177, 85, 86, 87, 177, 88, 177, 89, 177, 177, 177, 177, 177, 177, 177, 177, 177, 90, 177, 91, 177, 92, 177, 93, 177, 94, 95, 96, 97, 98, 99, 100, 101, 102, 177, 103, 177, 104, 177, 105, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 106, 177, 107, 177, 108, 177, 109, 110, 111, 177, 112, 113, 114, 177, 115, 177, 116, 177, 117, 177, 118, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 119, 177, 120, 177, 121, 122, 123, 124, 125, 177, 126, 177, 127, 177, 128, 177, 129, 177, 130, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 131, 177, 132, 133, 134, 177, 135, 177, 136, 177, 137, 177, 138, 177, 139, 177, 140, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 141, 177, 142, 177, 143, 177, 144, 177, 145, 177, 146, 177, 147, 177, 148, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 149, 177, 150, 177, 151, 177, 152, 177, 153, 177, 154, 177, 155, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 156, 177, 157, 177, 158, 177, 159, 177, 160, 177, 161, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 162, 177, 163, 177, 164, 177, 165, 177, 166, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 167, 177, 168, 177, 169, 177, 170, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 171, 177, 172, 177, 173, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 174, 177, 175, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 176, 177]

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  unfold vectors rows prepareVectors
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, eq_self, and_true, true_and]
  repeat' apply And.intro
  all_goals decide +kernel

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by decide +kernel

private theorem rankSourceWindow0 :
    checkIndexWindow (checkRankSource 512 codes ranks) 0 36 = true := by decide +kernel

private theorem rankSourceWindow36 :
    checkIndexWindow (checkRankSource 512 codes ranks) 36 36 = true := by decide +kernel

private theorem rankSourceWindow72 :
    checkIndexWindow (checkRankSource 512 codes ranks) 72 36 = true := by decide +kernel

private theorem rankSourceWindow108 :
    checkIndexWindow (checkRankSource 512 codes ranks) 108 36 = true := by decide +kernel

private theorem rankSourceWindow144 :
    checkIndexWindow (checkRankSource 512 codes ranks) 144 33 = true := by decide +kernel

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
    change i < 177 at hi
    by_cases inWindow0 : i < 36
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 36 rankSourceWindow0 (by omega) (by omega)
    by_cases inWindow36 : i < 72
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 36 36 rankSourceWindow36 (by omega) (by omega)
    by_cases inWindow72 : i < 108
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 72 36 rankSourceWindow72 (by omega) (by omega)
    by_cases inWindow108 : i < 144
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 108 36 rankSourceWindow108 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 144 33 rankSourceWindow144 (by omega) (by omega)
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
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0x0
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate100H8SmallGroup4
