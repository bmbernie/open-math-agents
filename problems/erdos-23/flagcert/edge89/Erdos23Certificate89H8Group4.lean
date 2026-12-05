import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate89H8Group4
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 68, 70, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 86, 88, 89, 90, 91, 92, 94, 102, 104, 105, 106, 108, 110, 112, 113, 114, 116, 118, 120, 121, 122, 124, 126, 136, 138, 140, 142, 144, 145, 146, 147, 148, 149, 150, 151, 152, 154, 156, 158, 170, 172, 174, 176, 177, 178, 180, 181, 182, 184, 186, 188, 190, 204, 206, 208, 209, 210, 211, 212, 214, 216, 218, 220, 222, 238, 240, 241, 242, 244, 246, 248, 250, 252, 254, 272, 274, 276, 278, 280, 282, 284, 286, 306, 308, 310, 312, 314, 316, 318, 340, 342, 344, 346, 348, 350, 374, 376, 378, 380, 382, 408, 410, 412, 414, 442, 444, 446, 476, 478, 510]

def vectors : DenseMomentVectors := [
    (32333026128491, #[63906, -12303, 1815, -20201, 1815, -20201, -17478, -5842, 1815, -20201, -17478, -5842, -17478, -5842, -8001, 2334, 1815, -20201, -17478, -5842, -17478, -5842, -8001, 2334, -17478, -5842, -8001, 2334, -8001, 2334, -660, 15116, -9269, 3230, 1305, 2522, 3230, 1305, 2522, -969, 3723, 2038, 3230, 1305, 2522, -969, 3723, 2038, -969, 3723, 2038, -632, -303, -5869, -9269, 2522, 3230, 1305, -969, 3723, 2522, 2038, 3230, 1305, -969, 3723, 2522, 2038, -969, 3723, -632, -303, 2038, -5869, -8347, -969, 3723, 3119, 3119, 1177, -969, 3723, 3119, 3119, 1177, -1981, 3604, -169, -169, -3235, -9269, 2522, 2522, 2038, 3230, 1305, -969, 3723, -969, 3723, -632, -303, 2522, 2038, 2038, -5869, -8347, 3119, 1177, -969, 3723, 3119, -1981, 3604, -169, 3119, 1177, -169, -3235, -8347, 1177, -969, 3723, -1981, 3604, 3119, -169, 3119, -169, 1177, -3235, -3223, -632, -303, -169, -169, 212, -169, 212, 212, -1136, -9269, 2522, 2522, 2038, 2522, 2038, 2038, -5869, -8347, 3119, 1177, 3119, 1177, -169, -3235, -8347, 1177, 3119, -169, 1177, -3235, -3223, -169, 212, 212, -1136, -8347, 1177, 1177, -3235, -3223, 212, -1136, -3223, -1136, -1508]),
    (77694265851917, #[0, 0, -17053, 9038, 21217, -11245, -1337, 1058, 24895, -13194, -2518, 1992, -14806, 11715, 11572, 12992, -29059, 15401, 14806, -11715, 2518, -1992, -9913, -11130, 1337, -1058, -8449, -9486, 6791, 7624, 0, 0, 5368, 1041, -2020, 8461, 1961, -3805, 9876, -3861, 13471, 7022, -11532, 22372, -10884, -3148, 1317, -461, -3196, 2146, 49, 3652, -7754, 4588, -6679, -6931, 11532, -22372, 3942, -2070, 9210, 308, -1961, 3805, 4655, -14224, -11551, -7175, 4100, -4775, -4543, 9647, -1358, -5708, -198, 4692, -3564, 7814, -678, 1209, -5596, 6193, 332, -8160, -1066, 0, 0, -3964, 3570, 754, -7837, -6995, 7730, -338, -1041, 2020, 5356, -14889, 4850, -6268, -5331, 11320, -11615, -7311, -2003, -6698, -372, -1495, 1195, -5644, 7021, 842, 0, 0, -4500, -8466, -926, 3759, 1419, -2190, 1044, -6150, 15642, 0, 0, -2343, -2542, -3159, -1818, 537, 8345, -4947, 6223, -13213, 3362, 5320, -733, 5508, -1380, -8116, -653, 9148, -6055, 8670, 1646, 10086, 2156, 7464, 7818, 2190, 2996, -868, 3506, -713, 998, -8345, 372, -1019, 8813, -4579, 750, -1419, 4238, -5114, 8116, 1380, 560, 198, -878, 736, -754, 3612, 733, 477, -2903, -383, 0]),
    (32859940727438, #[-11883, -25023, 13470, -8282, 13470, -8282, 1554, 12246, 13470, -8282, 1554, 12246, 1554, 12246, 18365, -10085, 13470, -8282, 1554, 12246, 1554, 12246, 18365, -10085, 1554, 12246, 18365, -10085, 18365, -10085, 6262, -9193, -7735, 1079, -3256, -9518, 1079, -3256, -9518, -2179, 2635, -7879, 1079, -3256, -9518, -2179, 2635, -7879, -2179, 2635, -7879, 10437, -3165, -942, -7735, -9518, 1079, -3256, -2179, 2635, -9518, -7879, 1079, -3256, -2179, 2635, -9518, -7879, -2179, 2635, 10437, -3165, -7879, -942, 9406, -2179, 2635, 3777, 3777, 5204, -2179, 2635, 3777, 3777, 5204, -20569, 6073, -3046, -3046, -3750, -7735, -9518, -9518, -7879, 1079, -3256, -2179, 2635, -2179, 2635, 10437, -3165, -9518, -7879, -7879, -942, 9406, 3777, 5204, -2179, 2635, 3777, -20569, 6073, -3046, 3777, 5204, -3046, -3750, 9406, 5204, -2179, 2635, -20569, 6073, 3777, -3046, 3777, -3046, 5204, -3750, -2709, 10437, -3165, -3046, -3046, 1152, -3046, 1152, 1152, 2859, -7735, -9518, -9518, -7879, -9518, -7879, -7879, -942, 9406, 3777, 5204, 3777, 5204, -3046, -3750, 9406, 5204, 3777, -3046, 5204, -3750, -2709, -3046, 1152, 1152, 2859, 9406, 5204, 5204, -3750, -2709, 1152, 2859, -2709, 2859, 2067]),
    (39682078707700, #[27489, -11677, -2613, -14922, -2613, -14922, 3348, 870, -2613, -14922, 3348, 870, 3348, 870, 5779, -22306, -2613, -14922, 3348, 870, 3348, 870, 5779, -22306, 3348, 870, 5779, -22306, 5779, -22306, -19177, -35212, -13817, 5693, 3781, -4947, 5693, 3781, -4947, 3542, 6826, 1488, 5693, 3781, -4947, 3542, 6826, 1488, 3542, 6826, 1488, -1852, 17105, 10479, -13817, -4947, 5693, 3781, 3542, 6826, -4947, 1488, 5693, 3781, 3542, 6826, -4947, 1488, 3542, 6826, -1852, 17105, 1488, 10479, 22, 3542, 6826, -5137, -5137, 3526, 3542, 6826, -5137, -5137, 3526, -2828, 4436, -1448, -1448, 943, -13817, -4947, -4947, 1488, 5693, 3781, 3542, 6826, 3542, 6826, -1852, 17105, -4947, 1488, 1488, 10479, 22, -5137, 3526, 3542, 6826, -5137, -2828, 4436, -1448, -5137, 3526, -1448, 943, 22, 3526, 3542, 6826, -2828, 4436, -5137, -1448, -5137, -1448, 3526, 943, -1167, -1852, 17105, -1448, -1448, 2745, -1448, 2745, 2745, 1491, -13817, -4947, -4947, 1488, -4947, 1488, 1488, 10479, 22, -5137, 3526, -5137, 3526, -1448, 943, 22, 3526, -5137, -1448, 3526, 943, -1167, -1448, 2745, 2745, 1491, 22, 3526, 3526, 943, -1167, 2745, 1491, -1167, 1491, -7108]),
    (45410365734800, #[0, 0, 22412, -1297, -16175, 936, -749, 1946, -20041, 1160, -285, 740, 4348, -11301, -6069, -10953, 13805, -799, -4348, 11301, 285, -740, 8811, 15901, 749, -1946, 7111, 12834, -9853, -17782, 0, 0, -7133, 1619, -2862, 5120, 615, -1088, 5534, 4425, -15651, -17482, 9403, -16623, 1912, -396, -7146, -3778, 155, -8117, -5344, 8761, 17400, -11446, 5148, -4844, -9403, 16623, 192, 5323, -302, 2994, -615, 1088, -4629, 13828, -3923, 16698, 1418, 3160, -6323, -12558, -491, 8261, 914, -232, 7424, -5470, 2675, 8355, -1340, -2468, -3658, 4487, -8132, 0, 0, 9119, -9415, -17, 6378, -5429, -1300, 5046, -1619, 2862, -4503, 14958, 994, 5262, -7835, -15560, -4508, 17184, 1561, 10235, 347, 3491, 7344, -789, -3439, -3865, 0, 0, 10139, 5097, -7260, -10252, -7, -5305, -2743, 4707, -13135, 0, 0, 2214, 1789, 3031, -68, 1450, 99, 1593, 5397, 10718, 1207, -7144, -3251, -7981, -1236, 18879, -3924, -4394, -310, 3818, 789, 4232, -777, -16400, -7050, 5305, -1841, -295, -2048, 1588, -2927, -99, -347, -10382, -4114, 7257, 10297, 7, -2313, 8277, -18879, 1236, 5697, -914, -9509, 9287, 17, -1866, 3251, 4598, 2586, -6371, 0]),
    (68143207979253, #[0, 0, -1488, 1109, 13455, -10026, -5391, -7180, -1145, 853, 1186, 1580, -5546, -7386, -11347, -8163, -10822, 8064, 5546, 7386, -1186, -1580, -1201, -864, 5391, 7180, 14108, 10149, -1560, -1122, 0, 0, -275, -14788, -21410, -5882, 3254, 4711, 783, -11555, 4917, 7026, 15211, 22022, 5200, -2685, 1412, 173, 10698, -3878, -10167, -657, 323, -1069, 2490, -1672, -15211, -22022, 4870, -5092, -1828, 13438, -3254, -4711, 13740, -8597, 2589, 6585, 13426, -8473, 5941, -2924, 6828, 9668, 637, -11179, 4688, 12248, 20243, -6741, -12945, 7664, 584, 8579, -9687, 0, 0, 2568, 2816, -4960, -212, 879, -5942, 7173, 14788, 21410, 11075, -4108, -2623, 1306, -506, 249, 5140, -10020, 562, -823, -140, 12431, 5503, 438, 2374, -17014, 0, 0, -595, -16831, -1889, -590, 1091, 655, -7028, -13259, 7788, 0, 0, 8992, 2890, 1181, 2648, -9870, -5102, 6608, -4778, 2352, -2692, 793, -5591, -2612, 1230, -5751, 773, -2003, 2570, -4251, -3833, 2414, -14173, -3590, -7776, -655, -4409, 10672, -22008, 6227, -2846, 5102, 140, -1860, -3997, 391, -1755, -1091, 699, -2772, 5751, -1230, 82, -637, 5939, 10489, 4960, -8216, 5591, -961, 909, 106, 0]),
    (81046018533865, #[-13138, 916, -8050, 19103, -8050, 19103, 3428, -967, -8050, 19103, 3428, -967, 3428, -967, 4777, 123, -8050, 19103, 3428, -967, 3428, -967, 4777, 123, 3428, -967, 4777, 123, 4777, 123, 4332, -1783, 17037, 3647, 2678, -2226, 3647, 2678, -2226, -6151, 3395, 1830, 3647, 2678, -2226, -6151, 3395, 1830, -6151, 3395, 1830, -5231, -22600, -3788, 17037, -2226, 3647, 2678, -6151, 3395, -2226, 1830, 3647, 2678, -6151, 3395, -2226, 1830, -6151, 3395, -5231, -22600, 1830, -3788, -2234, -6151, 3395, -3604, -3604, -7590, -6151, 3395, -3604, -3604, -7590, -5279, -9051, 8264, 8264, 13242, 17037, -2226, -2226, 1830, 3647, 2678, -6151, 3395, -6151, 3395, -5231, -22600, -2226, 1830, 1830, -3788, -2234, -3604, -7590, -6151, 3395, -3604, -5279, -9051, 8264, -3604, -7590, 8264, 13242, -2234, -7590, -6151, 3395, -5279, -9051, -3604, 8264, -3604, 8264, -7590, 13242, 3248, -5231, -22600, 8264, 8264, 6020, 8264, 6020, 6020, -9570, 17037, -2226, -2226, 1830, -2226, 1830, 1830, -3788, -2234, -3604, -7590, -3604, -7590, 8264, 13242, -2234, -7590, -3604, 8264, -7590, 13242, 3248, 8264, 6020, 6020, -9570, -2234, -7590, -7590, 13242, 3248, 6020, -9570, 3248, -9570, -5339]),
    (41663479094952, #[0, 0, -6074, 3929, -730, 473, 1628, 8144, -362, 234, 1540, 7703, 261, 1307, -8354, -15300, 7166, -4636, -261, -1307, -1540, -7703, 421, 772, -1628, -8144, 851, 1559, 7081, 12969, 0, 0, 4042, 16742, 6812, -4334, 15834, 6443, -3821, -10634, -12795, 5088, -2687, -1093, 6647, 2122, -5434, -9536, 2748, -5073, -10253, -22346, -2583, -4347, 486, -8846, 2687, 1093, -11962, -7704, -902, 12859, -15834, -6443, 794, -342, 9566, -1765, 10475, 5244, -2687, -311, -12863, -523, -3580, -12054, -7352, 2640, 9323, 2858, -1169, 7182, -8113, -1430, 17696, 0, 0, 11054, 3334, -3074, 241, -8644, -1213, 13396, -16742, -6812, 1328, 370, 10383, 5596, -1330, -154, 9768, -1945, -12326, -259, -3386, 9784, 1938, -543, 7542, -8640, 0, 0, 10930, -1496, 17502, 2677, -2907, -574, -11400, 8512, 12768, 0, 0, -9590, 1421, -9129, 888, 14698, -493, 7491, 26363, 3048, 8409, -1100, -11315, -1756, -10702, -1816, 4528, -4769, -4532, 2899, 9720, 3412, 9003, -1378, 5129, 574, 8446, -2013, 7919, -1286, -10718, 493, 3386, -15350, 286, -12508, -4090, 2907, -378, -12631, 1816, 10702, -228, 3580, -15543, -5011, 3074, -764, 11315, -462, -6349, -3838, 0]),
    (103881179676890, #[0, 0, -472, 242, -7972, 4097, 8091, 8111, -3503, 1800, 3809, 3818, 10996, 11022, -19674, -14789, 11947, -6139, -10996, -11022, -3809, -3818, 5769, 4336, -8091, -8111, 13129, 9869, 777, 584, 0, 0, 373, 9220, 7720, -3675, 4340, 3634, -1769, -6868, -9729, 9674, -12530, -10491, 4821, 2120, 3440, -3167, 4720, 7249, -6882, -1012, -591, -428, 6305, -4844, 12530, 10491, -5558, -2509, -6137, 5609, -4340, -3634, 3430, 10660, 453, -7232, 1667, 8076, -17102, -9996, -4713, -7238, -14407, -6338, -6811, 13436, 9304, -5632, -48, -8514, -4276, -8407, 16828, 0, 0, -3380, -3238, 1220, 2771, -2241, -5440, 8031, -9220, -7720, 5250, 10167, 886, 3774, -7515, -4392, 3056, -8525, -2291, -3181, -6782, 11766, -11843, 2552, -4705, -9399, 0, 0, -1586, -11069, 17114, -1529, 574, -19579, -1419, -1812, -11098, 0, 0, -4932, -4455, -2471, -4539, 16634, 1658, 14214, 25630, 14979, 4614, 1746, -983, 3455, -463, -1335, 126, -9449, 6756, 3557, 3564, 5463, -151, 6083, 10847, 19579, 2565, -10856, -2558, -4359, 4379, -1658, 6782, -432, 6040, 1369, -4838, -574, -4168, 3163, 1335, 463, -37, 14407, -146, -11050, -1220, -9485, 983, -84, -561, -5, 0]),
    (22257202631037, #[0, 0, 3172, -1956, -16350, 10082, 6867, 8079, 10682, -6587, -7220, -8494, 2954, 3475, -34, -4589, 2496, -1539, -2954, -3475, 7220, 8494, -145, -19640, -6867, -8079, 222, 30062, -43, -5832, 0, 0, -571, 12554, 8847, -4765, -13198, -9301, 5757, -5053, 543, 1301, -5400, -3805, 2571, -11827, 1456, 2500, 10544, -1558, -1460, 6098, 2358, 1179, 2945, -7008, 5400, 3805, 13330, -1088, -4085, -4456, 13198, 9301, 6555, -175, -7271, -3256, 12770, -1012, -31428, -12152, -4357, -6075, -6515, -12124, 1171, 2286, -7632, 10404, -11190, 1399, 4497, -5421, 5880, 0, 0, -7494, 9851, 2066, -1924, 6620, -979, 3516, -12554, -8847, 3473, -930, -12684, 1246, 20533, 7939, 6357, 755, 3615, 3969, 6850, 6101, -13768, 11181, -1614, -2805, 0, 0, 2097, 1011, -3352, -4575, -2172, -2802, 3689, -4975, 562, 0, 0, -7450, 12515, 6284, -11502, 3315, 889, 723, 4797, 1855, -807, 9611, -856, -4815, 900, -368, -4021, -450, 2493, -5106, 2301, 5416, -1659, 1201, 927, 2802, 4153, -10972, -3148, 3968, -206, -889, -6850, 6485, 2125, -7133, 10635, 2172, 3096, 2458, 368, -900, -17211, 6515, -2747, -13537, -2066, -4739, 856, 26344, 919, -5111, 0])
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

def group : EvaluatedRootGroup 25 8 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0x0
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate89H8Group4
