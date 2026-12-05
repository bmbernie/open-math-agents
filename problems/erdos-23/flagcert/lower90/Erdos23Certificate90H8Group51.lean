import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate90H8Group51
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 68, 70, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 94, 102, 104, 105, 106, 108, 110, 112, 113, 114, 116, 118, 120, 121, 122, 124, 126, 136, 138, 140, 142, 144, 145, 146, 147, 148, 149, 150, 151, 152, 154, 156, 158, 170, 172, 174, 176, 177, 178, 180, 181, 182, 184, 186, 188, 190, 204, 206, 208, 209, 210, 211, 212, 214, 216, 218, 220, 222, 238, 240, 241, 242, 244, 246, 248, 250, 252, 254, 272, 274, 276, 278, 280, 282, 284, 286, 306, 308, 310, 312, 314, 316, 318, 340, 342, 344, 346, 348, 350, 374, 376, 378, 380, 382, 408, 410, 412, 414, 442, 444, 446, 476, 478, 510]

def vectors : DenseMomentVectors := [
    (2293219360953669808, #[21741, 12396, -4319, -12262, -4319, -12262, -3812, -3220, -4319, -12262, -3812, -3220, -3812, -3220, -2127, 11403, -4319, -12262, -3812, -3220, -3812, -3220, -2127, 11403, -3812, -3220, -2127, 11403, -2127, 11403, -11497, -30431, -11828, 4118, 1316, 164, 4118, 1316, 164, 13843, -1238, 1258, 4118, 1316, 164, 13843, -1238, 1258, 13843, -1238, 1258, -18211, 6704, 12893, -11828, 164, 4118, 1316, 13843, -1238, 164, 1258, 4118, 1316, 13843, -1238, 164, 1258, 13843, -1238, -18211, 6704, 1258, 12893, -8979, 13843, -1238, -1070, -1070, -182, 13843, -1238, -1070, -1070, -182, -2599, 8077, -1697, -1697, 6675, -11828, 164, 164, 1258, 4118, 1316, 13843, -1238, 13843, -1238, -18211, 6704, 164, 1258, 1258, 12893, -8979, -1070, -182, 13843, -1238, -1070, -2599, 8077, -1697, -1070, -182, -1697, 6675, -8979, -182, 13843, -1238, -2599, 8077, -1070, -1697, -1070, -1697, -182, 6675, 7041, -18211, 6704, -1697, -1697, -5786, -1697, -5786, -5786, -7154, -11828, 164, 164, 1258, 164, 1258, 1258, 12893, -8979, -1070, -182, -1070, -182, -1697, 6675, -8979, -182, -1070, -1697, -182, 6675, 7041, -1697, -5786, -5786, -7154, -8979, -182, -182, 6675, 7041, -5786, -7154, 7041, -7154, 12318]),
    (3826204817165333856, #[0, 0, 145, -159, 1345, -1475, -1908, -8335, -1350, 1482, 1545, 6747, 8, 33, 476, -150, -139, 152, -8, -33, -1545, -6747, 4628, -1462, 1908, 8335, -4608, 1456, -496, 157, 0, 0, 1513, 11681, 10560, 5656, -9456, -8549, -5419, -1024, -987, -369, 46, 42, -440, 2601, 2902, 8576, -5463, -5749, -11321, -291, -842, 691, 14045, 1809, -46, -42, -12952, -12858, -4335, -11923, 9456, 8549, -9327, -8969, 643, -2978, -13801, -13769, -2701, -7815, -14018, 6417, 6889, 13842, 13808, -1255, 7505, -8381, 5422, 5709, -21423, -12663, -11155, 0, 0, 8536, 613, 3390, -14107, -624, 4306, 14031, -11681, -10560, 9404, 9046, 12993, 12898, 2713, 7849, -1790, 3078, 11936, -6445, -5577, -12172, 6209, -2642, -2942, 23439, 0, 0, -8640, 12521, 9606, 1235, -2744, -27, -286, 948, 909, 0, 0, 12228, -8917, -7450, 8881, 364, -13, -119, 279, 807, -919, -1195, -13010, -574, 10532, 52, 1501, -1451, 470, 5400, 11308, -5675, -8589, 268, -663, 27, -23494, -3124, 21367, 3046, 955, 13, 5577, -9619, 1396, 8601, -6196, 2744, -1159, -8575, -52, -10532, 14592, -6889, 11142, 8395, -3390, 1154, 13010, -14528, 124, -1565, 0]),
    (309833365576803904, #[0, 0, -50, 58, 4648, -5374, 1352, 4070, 3685, -4261, 1069, 3218, 2449, 7376, -2041, 4009, -8283, 9578, -2449, -7376, -1069, -3218, 908, -1783, -1352, -4070, 1145, -2249, -12, 24, 0, 0, -12, 3616, -5483, -1185, 2859, -4335, -933, -4155, 4169, -5030, -6553, 9936, 2194, 1676, -1895, 2205, 2145, -2383, 2787, 38, 83, 97, 1121, -2757, 6553, -9936, 7108, 6833, -3733, -2853, -2859, 4335, 12939, 769, -606, 4382, 11119, 2661, -3549, -7721, 2124, -9066, 1746, 4800, 6287, 27943, 14539, -535, -18064, -6565, -12226, -25630, 13955, 0, 0, -325, 4908, 427, 889, -2183, -3411, -3299, -3616, 5483, 11100, -265, 8811, 2115, -2814, -6121, -32, 4518, 1678, -7188, 1380, 17286, -2523, -17595, -7052, -15458, 0, 0, -268, -26114, 13133, 3892, 337, 3164, 7177, -19884, -4672, 0, 0, -13095, 4690, -10347, 3617, 17145, 773, -6957, 6324, 13759, 433, 5391, 695, 4374, 549, 1259, -19546, -1997, 4950, 3722, -1612, 3974, -1030, -3869, 16157, -3164, 11266, -12743, 8035, -11578, -8739, -773, -1380, -3044, 23801, -9014, -7566, -337, 3095, -8958, -1259, -549, 8696, -1746, -3867, -9554, -427, 3904, -695, 10968, -42, -117, 0]),
    (8734081229411511248, #[0, 0, -6074, 3929, -730, 473, 1628, 8144, -362, 234, 1540, 7703, 261, 1307, -8354, -15300, 7166, -4636, -261, -1307, -1540, -7703, 421, 772, -1628, -8144, 851, 1559, 7081, 12969, 0, 0, 4042, 16742, 6812, -4334, 15834, 6443, -3821, -10634, -12795, 5088, -2687, -1093, 6647, 2122, -5434, -9536, 2748, -5073, -10253, -22346, -2583, -4347, 486, -8846, 2687, 1093, -11962, -7704, -902, 12859, -15834, -6443, 794, -342, 9566, -1765, 10475, 5244, -2687, -311, -12863, -523, -3580, -12054, -7352, 2640, 9323, 2858, -1169, 7182, -8113, -1430, 17696, 0, 0, 11054, 3334, -3074, 241, -8644, -1213, 13396, -16742, -6812, 1328, 370, 10383, 5596, -1330, -154, 9768, -1945, -12326, -259, -3386, 9784, 1938, -543, 7542, -8640, 0, 0, 10930, -1496, 17502, 2677, -2907, -574, -11400, 8512, 12768, 0, 0, -9590, 1421, -9129, 888, 14698, -493, 7491, 26363, 3048, 8409, -1100, -11315, -1756, -10702, -1816, 4528, -4769, -4532, 2899, 9720, 3412, 9003, -1378, 5129, 574, 8446, -2013, 7919, -1286, -10718, 493, 3386, -15350, 286, -12508, -4090, 2907, -378, -12631, 1816, 10702, -228, 3580, -15543, -5011, 3074, -764, 11315, -462, -6349, -3838, 0]),
    (262556944556588176, #[21433, -12413, -1083, 773, -1083, 773, -3878, -4364, -1083, 773, -3878, -4364, -3878, -4364, -8048, -5926, -1083, 773, -3878, -4364, -3878, -4364, -8048, -5926, -3878, -4364, -8048, -5926, -8048, -5926, 8968, -25270, -17719, -5700, -2034, 2121, -5700, -2034, 2121, 3338, 6869, 14302, -5700, -2034, 2121, 3338, 6869, 14302, 3338, 6869, 14302, 10301, 6208, 2994, -17719, 2121, -5700, -2034, 3338, 6869, 2121, 14302, -5700, -2034, 3338, 6869, 2121, 14302, 3338, 6869, 10301, 6208, 14302, 2994, -1055, 3338, 6869, 43, 43, -9967, 3338, 6869, 43, 43, -9967, -8756, -6442, -2858, -2858, 11015, -17719, 2121, 2121, 14302, -5700, -2034, 3338, 6869, 3338, 6869, 10301, 6208, 2121, 14302, 14302, 2994, -1055, 43, -9967, 3338, 6869, 43, -8756, -6442, -2858, 43, -9967, -2858, 11015, -1055, -9967, 3338, 6869, -8756, -6442, 43, -2858, 43, -2858, -9967, 11015, -1033, 10301, 6208, -2858, -2858, -6821, -2858, -6821, -6821, 3221, -17719, 2121, 2121, 14302, 2121, 14302, 14302, 2994, -1055, 43, -9967, 43, -9967, -2858, 11015, -1055, -9967, 43, -2858, -9967, 11015, -1033, -2858, -6821, -6821, 3221, -1055, -9967, -9967, 11015, -1033, -6821, 3221, -1033, 3221, -7326]),
    (2414981163936977680, #[0, 0, -472, 242, -7972, 4097, 8091, 8111, -3503, 1800, 3809, 3818, 10996, 11022, -19674, -14789, 11947, -6139, -10996, -11022, -3809, -3818, 5769, 4336, -8091, -8111, 13129, 9869, 777, 584, 0, 0, 373, 9220, 7720, -3675, 4340, 3634, -1769, -6868, -9729, 9674, -12530, -10491, 4821, 2120, 3440, -3167, 4720, 7249, -6882, -1012, -591, -428, 6305, -4844, 12530, 10491, -5558, -2509, -6137, 5609, -4340, -3634, 3430, 10660, 453, -7232, 1667, 8076, -17102, -9996, -4713, -7238, -14407, -6338, -6811, 13436, 9304, -5632, -48, -8514, -4276, -8407, 16828, 0, 0, -3380, -3238, 1220, 2771, -2241, -5440, 8031, -9220, -7720, 5250, 10167, 886, 3774, -7515, -4392, 3056, -8525, -2291, -3181, -6782, 11766, -11843, 2552, -4705, -9399, 0, 0, -1586, -11069, 17114, -1529, 574, -19579, -1419, -1812, -11098, 0, 0, -4932, -4455, -2471, -4539, 16634, 1658, 14214, 25630, 14979, 4614, 1746, -983, 3455, -463, -1335, 126, -9449, 6756, 3557, 3564, 5463, -151, 6083, 10847, 19579, 2565, -10856, -2558, -4359, 4379, -1658, 6782, -432, 6040, 1369, -4838, -574, -4168, 3163, 1335, 463, -37, 14407, -146, -11050, -1220, -9485, 983, -84, -561, -5, 0]),
    (453969095888179344, #[5194, -8449, -1453, -10661, -1453, -10661, 520, 12418, -1453, -10661, 520, 12418, 520, 12418, 5139, -2813, -1453, -10661, 520, 12418, 520, 12418, 5139, -2813, 520, 12418, 5139, -2813, 5139, -2813, 13627, -12743, 3996, 5172, -917, -3854, 5172, -917, -3854, 8479, -348, -10574, 5172, -917, -3854, 8479, -348, -10574, 8479, -348, -10574, -10379, 13315, 11765, 3996, -3854, 5172, -917, 8479, -348, -3854, -10574, 5172, -917, 8479, -348, -3854, -10574, 8479, -348, -10379, 13315, -10574, 11765, 260, 8479, -348, -2603, -2603, 8356, 8479, -348, -2603, -2603, 8356, 3184, -6323, -297, -297, -11611, 3996, -3854, -3854, -10574, 5172, -917, 8479, -348, 8479, -348, -10379, 13315, -3854, -10574, -10574, 11765, 260, -2603, 8356, 8479, -348, -2603, 3184, -6323, -297, -2603, 8356, -297, -11611, 260, 8356, 8479, -348, 3184, -6323, -2603, -297, -2603, -297, 8356, -11611, 1148, -10379, 13315, -297, -297, 12683, -297, 12683, 12683, -14315, 3996, -3854, -3854, -10574, -3854, -10574, -10574, 11765, 260, -2603, 8356, -2603, 8356, -297, -11611, 260, 8356, -2603, -297, 8356, -11611, 1148, -297, 12683, 12683, -14315, 260, 8356, 8356, -11611, 1148, 12683, -14315, 1148, -14315, 7006]),
    (18037551474122576, #[0, 0, 3172, -1956, -16350, 10082, 6867, 8079, 10682, -6587, -7220, -8494, 2954, 3475, -34, -4589, 2496, -1539, -2954, -3475, 7220, 8494, -145, -19640, -6867, -8079, 222, 30062, -43, -5832, 0, 0, -571, 12554, 8847, -4765, -13198, -9301, 5757, -5053, 543, 1301, -5400, -3805, 2571, -11827, 1456, 2500, 10544, -1558, -1460, 6098, 2358, 1179, 2945, -7008, 5400, 3805, 13330, -1088, -4085, -4456, 13198, 9301, 6555, -175, -7271, -3256, 12770, -1012, -31428, -12152, -4357, -6075, -6515, -12124, 1171, 2286, -7632, 10404, -11190, 1399, 4497, -5421, 5880, 0, 0, -7494, 9851, 2066, -1924, 6620, -979, 3516, -12554, -8847, 3473, -930, -12684, 1246, 20533, 7939, 6357, 755, 3615, 3969, 6850, 6101, -13768, 11181, -1614, -2805, 0, 0, 2097, 1011, -3352, -4575, -2172, -2802, 3689, -4975, 562, 0, 0, -7450, 12515, 6284, -11502, 3315, 889, 723, 4797, 1855, -807, 9611, -856, -4815, 900, -368, -4021, -450, 2493, -5106, 2301, 5416, -1659, 1201, 927, 2802, 4153, -10972, -3148, 3968, -206, -889, -6850, 6485, 2125, -7133, 10635, 2172, 3096, 2458, 368, -900, -17211, 6515, -2747, -13537, -2066, -4739, 856, 26344, 919, -5111, 0]),
    (5470960559568399280, #[-28499, 1479, 4189, 2236, 4189, 2236, 770, 6127, 4189, 2236, 770, 6127, 770, 6127, 13860, 5272, 4189, 2236, 770, 6127, 770, 6127, 13860, 5272, 770, 6127, 13860, 5272, 13860, 5272, -7800, 44530, 15357, 1907, 577, -4223, 1907, 577, -4223, -120, -1308, -8297, 1907, 577, -4223, -120, -1308, -8297, -120, -1308, -8297, 9796, -21112, -11124, 15357, -4223, 1907, 577, -120, -1308, -4223, -8297, 1907, 577, -120, -1308, -4223, -8297, -120, -1308, 9796, -21112, -8297, -11124, 7070, -120, -1308, 2671, 2671, -624, -120, -1308, 2671, 2671, -624, -5858, 408, 855, 855, -6506, 15357, -4223, -4223, -8297, 1907, 577, -120, -1308, -120, -1308, 9796, -21112, -4223, -8297, -8297, -11124, 7070, 2671, -624, -120, -1308, 2671, -5858, 408, 855, 2671, -624, 855, -6506, 7070, -624, -120, -1308, -5858, 408, 2671, 855, 2671, 855, -624, -6506, -6348, 9796, -21112, 855, 855, 6473, 855, 6473, 6473, -30, 15357, -4223, -4223, -8297, -4223, -8297, -8297, -11124, 7070, 2671, -624, 2671, -624, 855, -6506, 7070, -624, 2671, 855, -624, -6506, -6348, 855, 6473, 6473, -30, 7070, -624, -624, -6506, -6348, 6473, -30, -6348, -30, 9204])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 177, 177, 32, 177, 33, 34, 35, 177, 36, 37, 38, 177, 39, 40, 41, 177, 42, 43, 44, 177, 45, 46, 47, 177, 48, 49, 50, 177, 51, 52, 53, 177, 177, 177, 177, 177, 54, 177, 55, 177, 56, 57, 58, 59, 60, 177, 61, 177, 62, 63, 64, 65, 66, 177, 67, 177, 68, 69, 70, 71, 72, 177, 73, 177, 177, 177, 177, 177, 177, 177, 74, 177, 75, 76, 77, 177, 78, 177, 79, 177, 80, 81, 82, 177, 83, 177, 84, 177, 85, 86, 87, 177, 88, 177, 89, 177, 177, 177, 177, 177, 177, 177, 177, 177, 90, 177, 91, 177, 92, 177, 93, 177, 94, 95, 96, 97, 98, 99, 100, 101, 102, 177, 103, 177, 104, 177, 105, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 106, 177, 107, 177, 108, 177, 109, 110, 111, 177, 112, 113, 114, 177, 115, 177, 116, 177, 117, 177, 118, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 119, 177, 120, 177, 121, 122, 123, 124, 125, 177, 126, 177, 127, 177, 128, 177, 129, 177, 130, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 131, 177, 132, 133, 134, 177, 135, 177, 136, 177, 137, 177, 138, 177, 139, 177, 140, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 141, 177, 142, 177, 143, 177, 144, 177, 145, 177, 146, 177, 147, 177, 148, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 149, 177, 150, 177, 151, 177, 152, 177, 153, 177, 154, 177, 155, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 156, 177, 157, 177, 158, 177, 159, 177, 160, 177, 161, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 162, 177, 163, 177, 164, 177, 165, 177, 166, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 167, 177, 168, 177, 169, 177, 170, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 171, 177, 172, 177, 173, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 174, 177, 175, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 177, 176, 177]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 512 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankSourceWindow24 : checkIndexWindow (checkRankSource 512 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankSourceWindow48 : checkIndexWindow (checkRankSource 512 codes ranks) 48 24 = true := by
  decide +kernel

private theorem rankSourceWindow72 : checkIndexWindow (checkRankSource 512 codes ranks) 72 24 = true := by
  decide +kernel

private theorem rankSourceWindow96 : checkIndexWindow (checkRankSource 512 codes ranks) 96 24 = true := by
  decide +kernel

private theorem rankSourceWindow120 : checkIndexWindow (checkRankSource 512 codes ranks) 120 24 = true := by
  decide +kernel

private theorem rankSourceWindow144 : checkIndexWindow (checkRankSource 512 codes ranks) 144 24 = true := by
  decide +kernel

private theorem rankSourceWindow168 : checkIndexWindow (checkRankSource 512 codes ranks) 168 9 = true := by
  decide +kernel

private theorem rankTargetWindow0 : checkIndexWindow (checkRankTarget 512 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankTargetWindow24 : checkIndexWindow (checkRankTarget 512 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankTargetWindow48 : checkIndexWindow (checkRankTarget 512 codes ranks) 48 24 = true := by
  decide +kernel

private theorem rankTargetWindow72 : checkIndexWindow (checkRankTarget 512 codes ranks) 72 24 = true := by
  decide +kernel

private theorem rankTargetWindow96 : checkIndexWindow (checkRankTarget 512 codes ranks) 96 24 = true := by
  decide +kernel

private theorem rankTargetWindow120 : checkIndexWindow (checkRankTarget 512 codes ranks) 120 24 = true := by
  decide +kernel

private theorem rankTargetWindow144 : checkIndexWindow (checkRankTarget 512 codes ranks) 144 24 = true := by
  decide +kernel

private theorem rankTargetWindow168 : checkIndexWindow (checkRankTarget 512 codes ranks) 168 24 = true := by
  decide +kernel

private theorem rankTargetWindow192 : checkIndexWindow (checkRankTarget 512 codes ranks) 192 24 = true := by
  decide +kernel

private theorem rankTargetWindow216 : checkIndexWindow (checkRankTarget 512 codes ranks) 216 24 = true := by
  decide +kernel

private theorem rankTargetWindow240 : checkIndexWindow (checkRankTarget 512 codes ranks) 240 24 = true := by
  decide +kernel

private theorem rankTargetWindow264 : checkIndexWindow (checkRankTarget 512 codes ranks) 264 24 = true := by
  decide +kernel

private theorem rankTargetWindow288 : checkIndexWindow (checkRankTarget 512 codes ranks) 288 24 = true := by
  decide +kernel

private theorem rankTargetWindow312 : checkIndexWindow (checkRankTarget 512 codes ranks) 312 24 = true := by
  decide +kernel

private theorem rankTargetWindow336 : checkIndexWindow (checkRankTarget 512 codes ranks) 336 24 = true := by
  decide +kernel

private theorem rankTargetWindow360 : checkIndexWindow (checkRankTarget 512 codes ranks) 360 24 = true := by
  decide +kernel

private theorem rankTargetWindow384 : checkIndexWindow (checkRankTarget 512 codes ranks) 384 24 = true := by
  decide +kernel

private theorem rankTargetWindow408 : checkIndexWindow (checkRankTarget 512 codes ranks) 408 24 = true := by
  decide +kernel

private theorem rankTargetWindow432 : checkIndexWindow (checkRankTarget 512 codes ranks) 432 24 = true := by
  decide +kernel

private theorem rankTargetWindow456 : checkIndexWindow (checkRankTarget 512 codes ranks) 456 24 = true := by
  decide +kernel

private theorem rankTargetWindow480 : checkIndexWindow (checkRankTarget 512 codes ranks) 480 24 = true := by
  decide +kernel

private theorem rankTargetWindow504 : checkIndexWindow (checkRankTarget 512 codes ranks) 504 8 = true := by
  decide +kernel

private theorem ranksChecked : checkCodeRanks 512 codes ranks = true := by
  apply checkCodeRanks_of_parts
  · intro i hi
    change i < 177 at hi
    by_cases hSource0 : i < 24
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
    by_cases hSource24 : i < 48
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 24 24 rankSourceWindow24 (by omega) (by omega)
    by_cases hSource48 : i < 72
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 48 24 rankSourceWindow48 (by omega) (by omega)
    by_cases hSource72 : i < 96
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 72 24 rankSourceWindow72 (by omega) (by omega)
    by_cases hSource96 : i < 120
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 96 24 rankSourceWindow96 (by omega) (by omega)
    by_cases hSource120 : i < 144
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 120 24 rankSourceWindow120 (by omega) (by omega)
    by_cases hSource144 : i < 168
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 144 24 rankSourceWindow144 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 168 9 rankSourceWindow168 (by omega) (by omega)
  · intro i hi
    change i < 512 at hi
    by_cases hTarget0 : i < 24
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 0 24 rankTargetWindow0 (by omega) (by omega)
    by_cases hTarget24 : i < 48
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 24 24 rankTargetWindow24 (by omega) (by omega)
    by_cases hTarget48 : i < 72
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 48 24 rankTargetWindow48 (by omega) (by omega)
    by_cases hTarget72 : i < 96
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 72 24 rankTargetWindow72 (by omega) (by omega)
    by_cases hTarget96 : i < 120
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 96 24 rankTargetWindow96 (by omega) (by omega)
    by_cases hTarget120 : i < 144
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 120 24 rankTargetWindow120 (by omega) (by omega)
    by_cases hTarget144 : i < 168
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 144 24 rankTargetWindow144 (by omega) (by omega)
    by_cases hTarget168 : i < 192
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 168 24 rankTargetWindow168 (by omega) (by omega)
    by_cases hTarget192 : i < 216
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 192 24 rankTargetWindow192 (by omega) (by omega)
    by_cases hTarget216 : i < 240
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 216 24 rankTargetWindow216 (by omega) (by omega)
    by_cases hTarget240 : i < 264
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 240 24 rankTargetWindow240 (by omega) (by omega)
    by_cases hTarget264 : i < 288
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 264 24 rankTargetWindow264 (by omega) (by omega)
    by_cases hTarget288 : i < 312
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 288 24 rankTargetWindow288 (by omega) (by omega)
    by_cases hTarget312 : i < 336
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 312 24 rankTargetWindow312 (by omega) (by omega)
    by_cases hTarget336 : i < 360
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 336 24 rankTargetWindow336 (by omega) (by omega)
    by_cases hTarget360 : i < 384
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 360 24 rankTargetWindow360 (by omega) (by omega)
    by_cases hTarget384 : i < 408
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 384 24 rankTargetWindow384 (by omega) (by omega)
    by_cases hTarget408 : i < 432
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 408 24 rankTargetWindow408 (by omega) (by omega)
    by_cases hTarget432 : i < 456
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 432 24 rankTargetWindow432 (by omega) (by omega)
    by_cases hTarget456 : i < 480
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 456 24 rankTargetWindow456 (by omega) (by omega)
    by_cases hTarget480 : i < 504
    · exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 480 24 rankTargetWindow480 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankTarget 512 codes ranks) 504 8 rankTargetWindow504 (by omega) (by omega)

theorem vectorsCorrect : vectors = prepareVectors codes rows := by
  have sizes : ∀ vector ∈ vectors, vector.2.size = codes.length := by decide +kernel
  exact (prepareVectors_momentRowsFromVectors codes vectors (checkCodeRanks_nodup _ _ _ ranksChecked) sizes).symm

theorem covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes :=
  momentRowsFromVectors_covers codes vectors

theorem ranksCorrect (i : Fin 512) : ranks[i.val]?.getD codes.length = codes.idxOf i.val :=
  checkCodeRanks_eq _ _ _ ranksChecked i

def group : EvaluatedRootGroup 25 8 90 90 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0x0
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate90H8Group51
