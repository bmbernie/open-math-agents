import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate89H8Group21
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 16, 17, 20, 21, 24, 25, 34, 36, 37, 40, 41, 42, 48, 49, 52, 53, 56, 57, 68, 72, 73, 74, 75, 80, 81, 84, 88, 89, 136, 138, 144, 145, 148, 149, 152, 170, 176, 177, 180, 181, 184, 272, 276, 280, 340, 344, 408]

def vectors : DenseMomentVectors := [
    (519017465528760, #[0, 0, 24015, -5633, -24015, 5633, -23133, 17193, -13848, 9736, 23133, -17193, 13848, -9736, 0, 0, 7939, 0, 0, -11166, -18750, 2743, -20157, -15575, 995, 3837, -5128, 32368, -7939, 20157, 15575, -995, -3837, 11166, 18750, -2743, 5128, -32368, 14684, -11691, 0, 0, 1230, -16025, -2856, 2721, -1230, 16025, 0, 0, -19045, -14684, 11691, 2856, -2721, 19045, 0]),
    (277619177811624, #[6261, 15553, -758, 5329, -758, 5329, 2980, -2049, 2087, -3616, 2980, -2049, 2087, -3616, -14676, 13671, 15411, -26372, -19483, -7213, 2524, 9792, 17700, -6354, -11611, -1564, -108, 7710, 15411, 17700, -6354, -11611, -1564, -7213, 2524, 9792, -108, 7710, -32937, -11213, 31718, -859, 30871, -5708, -7377, 3394, 30871, -5708, -23553, 384, -6061, -32937, -11213, -7377, 3394, -6061, 8883]),
    (344997974886708, #[0, 0, -2515, 5610, 2515, -5610, -6562, 5713, 24955, -15133, 6562, -5713, -24955, 15133, 0, 0, -1152, 0, 0, 9830, -2734, 9475, -29659, 14409, 24612, 22444, -20946, -30567, 1152, 29659, -14409, -24612, -22444, -9830, 2734, -9475, 20946, 30567, 4943, -965, 0, 0, -12768, -255, -3921, 7043, 12768, 255, 0, 0, 4035, -4943, 965, 3921, -7043, -4035, 0]),
    (75350797980084, #[0, 0, -5555, -5961, 5555, 5961, -30601, -21454, 6733, -889, 30601, 21454, -6733, 889, 0, 0, -3097, 0, 0, -10624, 11582, -4927, 12797, -33621, 12642, -8308, 21632, 7177, 3097, -12797, 33621, -12642, 8308, 10624, -11582, 4927, -21632, -7177, -1134, 2718, 0, 0, 19326, 10048, -2145, 9463, -19326, -10048, 0, 0, -24294, 1134, -2718, 2145, -9463, 24294, 0]),
    (48168909120420, #[-7089, -11289, -25157, 24379, -25157, 24379, -24519, -4944, 4234, 8292, -24519, -4944, 4234, 8292, -15318, 15780, -8686, 34501, -18292, 1725, 4172, 20937, 5943, -14190, -1012, -9154, 15256, -8565, -8686, 5943, -14190, -1012, -9154, 1725, 4172, 20937, 15256, -8565, -4764, 14758, -22908, 2966, 4290, 1576, 14731, -2312, 4290, 1576, 4057, -975, -5009, -4764, 14758, 14731, -2312, -5009, -6511]),
    (196549335704040, #[0, 0, 6082, 12420, -6082, -12420, 7764, -4879, -20925, 4540, -7764, 4879, 20925, -4540, 0, 0, -20302, 0, 0, 1870, -31152, 16568, -6873, 11460, 3923, -11198, 10302, 9710, 20302, 6873, -11460, -3923, 11198, -1870, 31152, -16568, -10302, -9710, 24400, -30868, 0, 0, 7975, 5367, -4332, 11387, -7975, -5367, 0, 0, 17228, -24400, 30868, 4332, -11387, -17228, 0]),
    (137689904048268, #[0, 0, -18109, -23217, 18109, 23217, 22974, 636, 15673, 800, -22974, -636, -15673, -800, 0, 0, 19936, 0, 0, 2045, 12469, 316, 15957, -7292, -20983, -813, 27911, 8106, -19936, -15957, 7292, 20983, 813, -2045, -12469, -316, -27911, -8106, -10130, 11197, 0, 0, 1319, -13544, -6917, -2437, -1319, 13544, 0, 0, -27219, 10130, -11197, 6917, 2437, 27219, 0]),
    (239458665236076, #[3064, 2598, 1523, -4969, 1523, -4969, 5009, -6672, -19769, -1518, 5009, -6672, -19769, -1518, 14153, 31835, 10820, 27331, -23319, 6607, -14594, -9626, 9171, -12734, -9166, -10156, -15032, -458, 10820, 9171, -12734, -9166, -10156, 6607, -14594, -9626, -15032, -458, -1264, -2391, -15753, 6408, -12480, 21745, 215, 17905, -12480, 21745, 19594, 32317, 1218, -1264, -2391, 215, 17905, 1218, -24788]),
    (271362474214392, #[-12008, 5339, -16290, 23144, -16290, 23144, -13859, 19666, 32868, -8950, -13859, 19666, 32868, -8950, -11540, -1121, -10986, 35452, -7074, -11881, -430, 2460, 6933, -12620, -918, -18737, 10903, -5869, -10986, 6933, -12620, -918, -18737, -11881, -430, 2460, 10903, -5869, -5996, 14149, 7916, 4682, -1169, 14109, -3318, -2191, -1169, 14109, 1760, -14816, -8047, -5996, 14149, -3318, -2191, -8047, 1652]),
    (39722747465940, #[23017, 3492, 3872, 14661, 3872, 14661, -29928, -2341, -10, -1003, -29928, -2341, -10, -1003, -3579, -16042, -12250, -24680, 828, -3812, -4540, 26787, -342, 18879, -10, -948, 5380, -2037, -12250, -342, 18879, -10, -948, -3812, -4540, 26787, 5380, -2037, 11184, -4102, 19895, -4035, 3414, -10989, 28139, -2141, 3414, -10989, -25624, -1089, -14491, 11184, -4102, 28139, -2141, -14491, -9796]),
    (110446180190280, #[16743, -32186, -9053, 3754, -9053, 3754, -7952, 9682, 13925, 44, -7952, 9682, 13925, 44, -6374, 16193, 38791, -33952, 13670, -15474, -14681, -12013, 8016, -3664, 3533, 5771, -498, 4355, 38791, 8016, -3664, 3533, 5771, -15474, -14681, -12013, -498, 4355, 4878, 4748, -2584, 18227, 19439, -3358, -7153, -8316, 19439, -3358, -9888, -8885, -3170, 4878, 4748, -7153, -8316, -3170, -2598]),
    (653505259439604, #[-31616, -9860, -9645, 5358, -9645, 5358, 12343, -22391, 13726, -1235, 12343, -22391, 13726, -1235, 35155, 5521, 2132, -5878, 2401, -10191, -1382, 11811, 1068, 26145, -2341, 8393, 388, -22913, 2132, 1068, 26145, -2341, 8393, -10191, -1382, 11811, 388, -22913, 3445, -1763, -27626, 17771, -7911, 9374, 9510, -10990, -7911, 9374, 12947, -23407, -4036, 3445, -1763, 9510, -10990, -4036, -3754]),
    (153041066277924, #[0, 0, -34070, 12708, 34070, -12708, -34821, -5651, 3340, 13630, 34821, 5651, -3340, -13630, 0, 0, -4347, 0, 0, -3437, 11891, 2930, -27573, 958, 20344, 6588, 6892, 10128, 4347, 27573, -958, -20344, -6588, 3437, -11891, -2930, -6892, -10128, -9944, -3438, 0, 0, 1841, 15906, 16695, -5274, -1841, -15906, 0, 0, -3674, 9944, 3438, -16695, 5274, 3674, 0]),
    (344421772525644, #[0, 0, 33134, -9067, -33134, 9067, -15719, -5889, -4596, -11630, 15719, 5889, 4596, 11630, 0, 0, -3578, 0, 0, 16819, -7154, -5261, 7379, -17206, -4438, -39287, 9711, 5788, 3578, -7379, 17206, 4438, 39287, -16819, 7154, 5261, -9711, -5788, 11426, 6819, 0, 0, 8653, -22321, 9082, 9273, -8653, 22321, 0, 0, -6860, -11426, -6819, -9082, -9273, 6860, 0]),
    (167125581546396, #[18111, 25303, 8484, -11606, 8484, -11606, -2990, 33804, -13482, 5146, -2990, 33804, -13482, 5146, -25360, -8809, 13509, 6233, 6313, -3429, -9823, -12374, 7099, -10873, -130, -18361, -6153, -694, 13509, 7099, -10873, -130, -18361, -3429, -9823, -12374, -6153, -694, -3704, 4467, 10289, 2441, -3131, -1241, -19326, 1584, -3131, -1241, -15189, 12984, 27450, -3704, 4467, -19326, 1584, 27450, 16225]),
    (292632881776884, #[19307, -5958, 14775, -15664, 14775, -15664, -18342, 2419, -4921, 11138, -18342, 2419, -4921, 11138, -4925, -1305, 14718, -11398, -15754, -14024, 8660, -6899, 1388, 13402, 3854, 5739, 4335, -9305, 14718, 1388, 13402, 3854, 5739, -14024, 8660, -6899, 4335, -9305, -15521, 1059, 28454, 4235, 16062, -24361, 8428, 3494, 16062, -24361, -30704, 36253, -7075, -15521, 1059, 8428, 3494, -7075, 260]),
    (381256576011564, #[11870, -40077, 4834, -6183, 4834, -6183, -6025, -17985, 6252, -1308, -6025, -17985, 6252, -1308, 3543, 8966, 19784, -28410, -6766, -16509, 3520, -9739, 9985, 25993, 3937, 15224, 4968, -5969, 19784, 9985, 25993, 3937, 15224, -16509, 3520, -9739, 4968, -5969, -21159, 3624, -778, 29155, 12205, -7842, -2223, -3941, 12205, -7842, -10496, -14571, 2438, -21159, 3624, -2223, -3941, 2438, -10288]),
    (409963543305228, #[0, 0, -41886, 15795, 41886, -15795, -15175, 1262, -18075, 10731, 15175, -1262, 18075, -10731, 0, 0, 321, 0, 0, -17260, 19118, 539, 1040, 3810, 4146, 5697, -13331, 8702, -321, -1040, -3810, -4146, -5697, 17260, -19118, -539, 13331, -8702, -23102, 1570, 0, 0, 21861, 16325, 7577, -252, -21861, -16325, 0, 0, 1351, 23102, -1570, -7577, 252, -1351, 0]),
    (40087934429136, #[0, 0, -16591, 1830, 16591, -1830, 20337, -7110, 3334, 14574, -20337, 7110, -3334, -14574, 0, 0, -9741, 0, 0, 30181, 7135, 12212, 1491, 8192, -3171, -25705, 5349, 208, 9741, -1491, -8192, 3171, 25705, -30181, -7135, -12212, -5349, -208, -15624, -1110, 0, 0, 12362, -23811, -17600, -10500, -12362, 23811, 0, 0, -25961, 15624, 1110, 17600, 10500, 25961, 0]),
    (143289992057916, #[16227, -3475, 23869, -23827, 23869, -23827, -21110, -5748, -5570, 1304, -21110, -5748, -5570, 1304, 10544, -9059, 18696, -26863, -5830, -5837, 2272, -18253, 233, 23964, 3631, 13153, -2712, -1413, 18696, 233, 23964, 3631, 13153, -5837, 2272, -18253, -2712, -1413, -17054, 22949, -2474, 1160, 5883, -6429, 11153, -3066, 5883, -6429, -9655, 6790, 263, -17054, 22949, 11153, -3066, 263, -17121]),
    (162077571929856, #[14442, 2024, -1202, 2000, -1202, 2000, -13715, 21273, 6968, -2201, -13715, 21273, 6968, -2201, -7213, 11985, 28208, -51569, -2190, -21658, -9888, 10421, 24559, -1236, -6308, 5806, 3865, 2644, 28208, 24559, -1236, -6308, 5806, -21658, -9888, 10421, 3865, 2644, 6369, -3123, 13996, -14322, 3379, 724, 1111, 4130, 3379, 724, -5660, -15942, -12378, 6369, -3123, 1111, 4130, -12378, 5596]),
    (4416072570888, #[0, 0, 26843, -3210, -26843, 3210, -25953, -5673, -16545, 6581, 25953, 5673, 16545, -6581, 0, 0, -5971, 0, 0, 913, 23379, -16265, 9305, -19156, -17654, -16411, 4015, 19101, 5971, -9305, 19156, 17654, 16411, -913, -23379, 16265, -4015, -19101, 9807, 17826, 0, 0, 9622, -12877, -7144, -1832, -9622, 12877, 0, 0, -16017, -9807, -17826, 7144, 1832, 16017, 0]),
    (69895453778172, #[8022, 34985, -3208, 2283, -3208, 2283, 12213, 27629, -10725, -4444, 12213, 27629, -10725, -4444, -28297, -13631, 6764, 18550, 4602, -2492, -6535, -11355, 6427, -10636, -3285, -11528, -4176, -1474, 6764, 6427, -10636, -3285, -11528, -2492, -6535, -11355, -4176, -1474, -3550, -6447, 11846, -14513, 3917, -2860, -19889, 3772, 3917, -2860, 2823, 21903, 29475, -3550, -6447, -19889, 3772, 29475, 24505]),
    (256265306865744, #[0, 0, -16456, 5971, 16456, -5971, -5660, -40113, -20319, -2987, 5660, 40113, 20319, 2987, 0, 0, -10947, 0, 0, 24080, 3176, 18684, -17289, 11976, 5003, -10376, 2805, -1714, 10947, 17289, -11976, -5003, 10376, -24080, -3176, -18684, -2805, 1714, 2972, 8581, 0, 0, 8894, -13207, -13743, 13328, -8894, 13207, 0, 0, -16837, -2972, -8581, 13743, -13328, 16837, 0]),
    (177770629015716, #[18176, 5483, 18666, -16227, 18666, -16227, -15483, 12691, -3617, -2611, -15483, 12691, -3617, -2611, -10945, 3606, 26155, -46341, -15398, -14396, 643, 5873, 19449, 18227, -10835, 653, 4145, -4743, 26155, 19449, 18227, -10835, 653, -14396, 643, 5873, 4145, -4743, -10556, -5997, 17092, 1200, 11175, -7151, -8048, 2959, 11175, -7151, -10311, 14043, 5719, -10556, -5997, -8048, 2959, 5719, 3541]),
    (124437527030784, #[0, 0, 18024, -8797, -18024, 8797, 5905, 20611, 24620, -12957, -5905, -20611, -24620, 12957, 0, 0, -7267, 0, 0, 4534, -21591, 20608, 1087, -1242, -9634, 4626, -2069, 1539, 7267, -1087, 1242, 9634, -4626, -4534, 21591, -20608, 2069, -1539, 26577, -14687, 0, 0, -7592, -968, 14412, 10291, 7592, 968, 0, 0, -31337, -26577, 14687, -14412, -10291, 31337, 0]),
    (195479839791324, #[-11230, -6133, -1168, 15737, -1168, 15737, -15505, -18224, 11832, 3833, -15505, -18224, 11832, 3833, 12314, 5114, -3297, -29712, -6051, 6666, -3049, 22409, -1640, 5570, -4152, 2509, -3203, 6953, -3297, -1640, 5570, -4152, 2509, 6666, -3049, 22409, -3203, 6953, -15714, 9215, 12812, 2138, 2669, 2315, 26800, 6939, 2669, 2315, -19186, -32068, -28537, -15714, 9215, 26800, 6939, -28537, -2457])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 57, 57, 6, 7, 8, 9, 57, 57, 57, 57, 10, 11, 57, 57, 12, 13, 57, 57, 14, 15, 57, 57, 57, 57, 57, 57, 57, 57, 16, 57, 17, 18, 57, 57, 19, 20, 21, 57, 57, 57, 57, 57, 22, 23, 57, 57, 24, 25, 57, 57, 26, 27, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 28, 57, 57, 57, 29, 30, 31, 32, 57, 57, 57, 57, 33, 34, 57, 57, 35, 57, 57, 57, 36, 37, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 38, 57, 39, 57, 57, 57, 57, 57, 40, 41, 57, 57, 42, 43, 57, 57, 44, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 45, 57, 57, 57, 57, 57, 46, 47, 57, 57, 48, 49, 57, 57, 50, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 51, 57, 57, 57, 52, 57, 57, 57, 53, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 54, 57, 57, 57, 55, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 512 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankSourceWindow24 : checkIndexWindow (checkRankSource 512 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankSourceWindow48 : checkIndexWindow (checkRankSource 512 codes ranks) 48 9 = true := by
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
    change i < 57 at hi
    by_cases hSource0 : i < 24
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
    by_cases hSource24 : i < 48
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 24 24 rankSourceWindow24 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 48 9 rankSourceWindow48 (by omega) (by omega)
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
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0xd
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate89H8Group21
