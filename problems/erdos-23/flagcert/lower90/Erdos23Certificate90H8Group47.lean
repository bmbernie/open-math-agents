import DenseGramSourceRows
import VectorMomentReplay
import FastOrbitMomentGroup

namespace Erdos23Certificate90H8Group47
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def codes : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29, 34, 36, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61, 68, 72, 73, 76, 80, 81, 84, 88, 89, 92, 136, 140, 144, 145, 148, 149, 152, 156, 204, 208, 209, 212, 216, 220, 272, 276, 280, 284, 340, 344, 348, 408, 412, 476]

def vectors : DenseMomentVectors := [
    (6455438358131334528, #[26691, -2091, -4810, -8075, -148, -16095, -148, -16095, -3356, -11025, -148, -16095, -3356, -11025, -3356, -11025, -16997, -2298, -32825, 17866, 10585, 17866, 10585, 15368, 2523, 17866, 10585, 15368, 2523, 15368, 2523, 10515, 23719, 9148, -20619, 10586, -13311, -20619, 10586, -13311, 5611, -3881, -1265, 9148, -13311, -20619, 10586, 5611, -3881, -13311, -1265, -3839, 5611, -3881, 12578, 12578, -7379, 9148, -13311, -13311, -1265, -3839, 12578, -7379, -3839, -7379, 14166]),
    (6110586390741595840, #[15083, -28950, 17094, -19874, 4574, 12327, 4574, 12327, -15389, -18639, 4574, 12327, -15389, -18639, -15389, -18639, -19501, -11095, -1138, -2571, -401, -2571, -401, 9745, 1094, -2571, -401, 9745, 1094, 9745, 1094, -12646, -3177, -8563, -3863, -7904, -1873, -3863, -7904, -1873, -6988, 24841, 12932, -8563, -1873, -3863, -7904, -6988, 24841, -1873, 12932, -11315, -6988, 24841, 16691, 16691, -15401, -8563, -1873, -1873, 12932, -11315, 16691, -15401, -11315, -15401, 9401]),
    (4885271536652680448, #[-7985, 15803, 10400, 20945, -856, -7040, -856, -7040, -13985, -1300, -856, -7040, -13985, -1300, -13985, -1300, -9278, 3049, -49675, 22976, 6191, 22976, 6191, 9313, 382, 22976, 6191, 9313, 382, 9313, 382, -14815, 35687, -9970, 798, -19456, 1404, 798, -19456, 1404, 373, -10482, -4558, -9970, 1404, 798, -19456, 373, -10482, 1404, -4558, -7733, 373, -10482, 3510, 3510, 6389, -9970, 1404, 1404, -4558, -7733, 3510, 6389, -7733, 6389, 14251]),
    (2491072864245530048, #[-7519, 7302, -13981, 12000, -2991, -11454, -2991, -11454, 13087, 9824, -2991, -11454, 13087, 9824, 13087, 9824, 5346, -6918, -5035, -846, 22056, -846, 22056, -5831, -13095, -846, 22056, -5831, -13095, -5831, -13095, 10116, 25848, 7676, -14536, 12333, 10150, -14536, 12333, 10150, 4999, -29054, 498, 7676, 10150, -14536, 12333, 4999, -29054, 10150, 498, -12470, 4999, -29054, -7550, -7550, 7616, 7676, 10150, 10150, 498, -12470, -7550, 7616, -12470, 7616, 8487]),
    (1459962898426322048, #[4773, -54913, 11906, -13547, 6930, 7530, 6930, 7530, -7106, -17996, 6930, 7530, -7106, -17996, -7106, -17996, -7606, 12828, 13286, -8771, -12800, -8771, -12800, 12656, 1409, -8771, -12800, 12656, 1409, 12656, 1409, -6616, -10736, -2171, -12101, 9919, 1249, -12101, 9919, 1249, 2028, 22772, 3018, -2171, 1249, -12101, 9919, 2028, 22772, 1249, 3018, -6853, 2028, 22772, -8243, -8243, -15409, -2171, 1249, 1249, 3018, -6853, -8243, -15409, -6853, -15409, 4712]),
    (1286961516132937920, #[0, 0, 0, 0, 2246, 1458, -2716, -1763, -2829, 3712, 470, 305, 16345, -21444, -13516, 17732, 0, 0, 0, 1086, 81, -1314, -97, -1240, 233, 227, 17, 7166, -1345, -5926, 1112, 0, 0, 15913, -2472, -2675, -24289, 14279, 15454, -20844, 2958, -32707, 13046, -19244, 28250, -11807, -12779, -3577, 39554, 26330, -15777, -1322, 619, -6847, -16039, 19396, 3739, 3331, -2041, -7406, 2731, 7636, -3357, -21601, -6314, 17862, 0]),
    (371429713711995840, #[-22910, -31084, -1855, 11765, -2159, 3299, -2159, 3299, 12498, 15510, -2159, 3299, 12498, 15510, 12498, 15510, 22561, -522, 9615, -8040, 705, -8040, 705, -10632, -530, -8040, 705, -10632, -530, -10632, -530, 9178, -7168, -3197, 7932, -6245, 12851, 7932, -6245, 12851, -9108, -3226, -2201, -3197, 12851, 7932, -6245, -9108, -3226, 12851, -2201, 20910, -9108, -3226, -30818, -30818, -4921, -3197, 12851, 12851, -2201, 20910, -30818, -4921, 20910, -4921, 1381]),
    (635305656643386432, #[21045, 106, -14194, -21123, 5418, -6490, 5418, -6490, 8424, 5712, 5418, -6490, 8424, 5712, 8424, 5712, -4314, 14586, 29320, -10921, -10348, -10921, -10348, 3803, 11271, -10921, -10348, 3803, 11271, 3803, 11271, 16719, -14781, 11029, 6584, 25806, -15386, 6584, 25806, -15386, 10275, -11326, -14718, 11029, -15386, 6584, 25806, 10275, -11326, -15386, -14718, 4650, 10275, -11326, -3636, -3636, 9063, 11029, -15386, -15386, -14718, 4650, -3636, 9063, 4650, 9063, -8721]),
    (9638667484757077888, #[0, 0, 0, 0, -72, 188, 5342, -13978, -2937, 8329, -5270, 13791, 2977, -8442, -40, 113, 0, 0, 0, 81, 201, -6035, -14953, -10748, 3691, 5954, 14752, 10894, -3742, -146, 50, 0, 0, 140, -971, -11754, 370, 985, 11914, -822, -479, -236, 155, -10436, 17120, -13, -160, 35689, 17596, 16536, -11536, 35114, -35210, -17360, -191, 14257, -18853, 10296, -16906, -16298, 11381, -35592, -14066, 19109, 478, -257, 0]),
    (13056976835959156672, #[-18858, 21678, 5654, 5593, -2461, 4672, -2461, 4672, 3233, 13039, -2461, 4672, 3233, 13039, 3233, 13039, 12301, -14095, -82, -6979, 3662, -6979, 3662, -5711, 6091, -6979, 3662, -5711, 6091, -5711, 6091, -12286, -4752, -2146, 12463, -24904, 18259, 12463, -24904, 18259, -23007, -4341, 14332, -2146, 18259, 12463, -24904, -23007, -4341, 18259, 14332, -3632, -23007, -4341, -14489, -14489, -9451, -2146, 18259, 18259, 14332, -3632, -14489, -9451, -3632, -9451, 5323]),
    (2059148624058403328, #[-15589, 11532, -6045, 10391, -5681, 3610, -5681, 3610, 17392, 7826, -5681, 3610, 17392, 7826, 17392, 7826, 15463, -29668, 11855, -8895, 14787, -8895, 14787, -10175, -12712, -8895, 14787, -10175, -12712, -10175, -12712, -11097, 13212, -2918, -6766, 6357, 17118, -6766, 6357, 17118, -7275, -17801, 15071, -2918, 17118, -6766, 6357, -7275, -17801, 17118, 15071, -12487, -7275, -17801, -10813, -10813, 3078, -2918, 17118, 17118, 15071, -12487, -10813, 3078, -12487, 3078, 18054]),
    (707970856201493632, #[9964, 24957, -9113, -6598, -7517, -17925, -7517, -17925, 24074, 13843, -7517, -17925, 24074, 13843, 24074, 13843, 1532, -15351, -9458, 5937, 20338, 5937, 20338, 654, -3768, 5937, 20338, 654, -3768, 654, -3768, 6766, 9341, 2826, 3892, 14090, -8686, 3892, 14090, -8686, -11069, -25996, 4842, 2826, -8686, 3892, 14090, -11069, -25996, -8686, 4842, -2672, -11069, -25996, 1975, 1975, -4743, 2826, -8686, -8686, 4842, -2672, 1975, -4743, -2672, -4743, 13033]),
    (4835248684512196544, #[0, 0, 0, 0, -406, 4254, 630, -6606, 1035, 1771, -224, 2352, -2906, -4974, 1871, 3203, 0, 0, 0, 14288, 3692, -22189, -5733, -6689, -6931, 7901, 2042, 18785, 19466, -12096, -12534, 0, 0, 12232, 8413, 6728, -4997, -23627, -18896, -11719, -7361, 1092, -28273, -18997, 12267, 15214, 12167, 11431, -1696, 13694, 43907, -3475, -4070, 604, -20506, 31845, 6493, 6764, -8696, -548, -15635, 9759, -11340, -18234, -6284, 11741, 0]),
    (898497483033439168, #[-16942, -23435, 6173, 11272, -4985, 17061, -4985, 17061, -2882, -2559, -4985, 17061, -2882, -2559, -2882, -2559, 23280, -4496, 8166, -15975, -4362, -15975, -4362, 4086, 3446, -15975, -4362, 4086, 3446, 4086, 3446, -19586, -7164, -5322, 9583, -14155, 17519, 9583, -14155, 17519, -8977, 7956, 18813, -5322, 17519, 9583, -14155, -8977, 7956, 17519, 18813, 1446, -8977, 7956, -14437, -14437, -19191, -5322, 17519, 17519, 18813, 1446, -14437, -19191, 1446, -19191, 1049]),
    (6420129992155371712, #[-6189, 26776, -244, 8156, -5866, 11395, -5866, 11395, -4234, 6836, -5866, 11395, -4234, 6836, -4234, 6836, -4099, -27489, 2983, -1240, 3183, -1240, 3183, -15921, -6121, -1240, 3183, -15921, -6121, -15921, -6121, -2873, 7403, -9709, 11466, -23872, 13141, 11466, -23872, 13141, -15848, 8086, 17273, -9709, 13141, 11466, -23872, -15848, 8086, 13141, 17273, 16831, -15848, 8086, 8931, 8931, -9881, -9709, 13141, 13141, 17273, 16831, 8931, -9881, 16831, -9881, -9468]),
    (1712872197179142208, #[0, 0, 0, 0, -2925, 4003, -8884, 12159, -36993, 13368, 11809, -16163, 27830, -10057, 9163, -3311, 0, 0, 0, 7154, -6672, 21730, -20264, 1514, 25651, -28884, 26935, -1139, -19298, -375, -6354, 0, 0, 453, -20393, -7245, -7997, 15342, 5451, 9647, -431, 2543, -7676, 1376, -3776, 5051, 1795, -1309, 7723, 8787, -23316, 15499, 1740, -10266, -506, -1537, 4224, -1830, -790, -5871, 30992, -11660, 2042, -3178, -3839, -1046, 0]),
    (2804270751754937344, #[-25008, 39706, -9308, 20396, -6418, 3412, -6418, 3412, 8220, 12774, -6418, 3412, 8220, 12774, 8220, 12774, 12929, -9010, 9425, -5818, 10464, -5818, 10464, -16821, -10635, -5818, 10464, -16821, -10635, -16821, -10635, -19957, -12517, -304, 7393, -11153, 13033, 7393, -11153, 13033, -16978, -9488, 15906, -304, 13033, 7393, -11153, -16978, -9488, 13033, 15906, 10749, -16978, -9488, 6105, 6105, 2904, -304, 13033, 13033, 15906, 10749, 6105, 2904, 10749, 2904, 594]),
    (11488815157288815104, #[16487, -11418, -12294, -5524, 1725, -6732, 1725, -6732, -2316, 6172, 1725, -6732, -2316, 6172, -2316, 6172, -9538, 35008, -1004, 7932, -17135, 7932, -17135, 10046, 7434, 7932, -17135, 10046, 7434, 10046, 7434, 11554, 2712, 12532, 11284, 4078, -20739, 11284, 4078, -20739, 4339, 1250, -21509, 12532, -20739, 11284, 4078, 4339, 1250, -20739, -21509, 19033, 4339, 1250, 4836, 4836, -2204, 12532, -20739, -20739, -21509, 19033, 4836, -2204, 19033, -2204, -6342]),
    (802461937186797888, #[0, 0, 0, 0, 5609, 11220, -1782, -3565, -8620, -3512, -3827, -7655, -4015, -1636, 12635, 5147, 0, 0, 0, 20888, -27332, -6637, 8685, -858, 14418, -14251, 18647, -400, 6715, 1257, -21133, 0, 0, 18165, -9925, -21632, 932, -4622, -10075, 3925, -3146, -1089, -41051, -5772, -7678, 14547, 31708, 1000, 346, 6135, 13044, 21100, 2146, 743, -4771, 1516, -5852, -12393, -7067, 3753, 28007, 9827, 3255, -2726, -30928, 8578, 0]),
    (67189439639558720, #[-9539, -9377, -22141, -5081, 9794, -9821, 9794, -9821, 18667, 1588, 9794, -9821, 18667, 1588, 18667, 1588, 5507, 1614, 6691, -2497, 3832, -2497, 3832, -2503, -5936, -2497, 3832, -2503, -5936, -2503, -5936, 20103, 49158, -5440, -7831, 13854, 4190, -7831, 13854, 4190, 20661, -12964, -8554, -5440, 4190, -7831, 13854, 20661, -12964, 4190, -8554, -12341, 20661, -12964, -14604, -14604, 301, -5440, 4190, 4190, -8554, -12341, -14604, 301, -12341, 301, 23113]),
    (6234241891565295168, #[0, 0, 0, 0, 2250, -18923, -829, 6973, 3472, -2753, -1421, 11950, 2026, -1606, -5499, 4359, 0, 0, 0, -9362, 7781, 3450, -2867, -3392, -8409, 5912, -4914, -1979, -4907, 5371, 13315, 0, 0, 2047, 10256, 11647, -15371, 5984, 6796, -16829, 9246, -32650, 57466, -754, 10453, -16240, -18443, -3407, 12031, 1413, -21176, -1860, -5839, 20618, 279, -103, 6760, -1292, 13958, 6376, -36290, -1085, -176, 3945, 2945, -10705, 0]),
    (15234217661050883264, #[-17181, 30331, -8011, 12127, -5923, 5887, -5923, 5887, 9386, 10108, -5923, 5887, 9386, 10108, 9386, 10108, 8617, -32625, -7324, -1010, 18068, -1010, 18068, -11395, -7007, -1010, 18068, -11395, -7007, -11395, -7007, 1818, 23388, 4027, 3539, -16962, 10961, 3539, -16962, 10961, -18488, -14781, 12308, 4027, 10961, 3539, -16962, -18488, -14781, 10961, 12308, -4974, -18488, -14781, 14242, 14242, -2077, 4027, 10961, 10961, 12308, -4974, 14242, -2077, -4974, -2077, 5522])
  ]

def ranks : Array ℕ := #[0, 1, 2, 3, 4, 5, 67, 67, 6, 7, 67, 67, 8, 9, 67, 67, 10, 11, 67, 67, 12, 13, 67, 67, 14, 15, 67, 67, 16, 17, 67, 67, 67, 67, 18, 67, 19, 20, 67, 67, 21, 22, 67, 67, 23, 24, 67, 67, 25, 26, 67, 67, 27, 28, 67, 67, 29, 30, 67, 67, 31, 32, 67, 67, 67, 67, 67, 67, 33, 67, 67, 67, 34, 35, 67, 67, 36, 67, 67, 67, 37, 38, 67, 67, 39, 67, 67, 67, 40, 41, 67, 67, 42, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 43, 67, 67, 67, 44, 67, 67, 67, 45, 46, 67, 67, 47, 48, 67, 67, 49, 67, 67, 67, 50, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 51, 67, 67, 67, 52, 53, 67, 67, 54, 67, 67, 67, 55, 67, 67, 67, 56, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 57, 67, 67, 67, 58, 67, 67, 67, 59, 67, 67, 67, 60, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 61, 67, 67, 67, 62, 67, 67, 67, 63, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 64, 67, 67, 67, 65, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 66, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]

def rows : MomentBlockRows := momentRowsFromVectors codes vectors

private theorem rankSourceWindow0 : checkIndexWindow (checkRankSource 512 codes ranks) 0 24 = true := by
  decide +kernel

private theorem rankSourceWindow24 : checkIndexWindow (checkRankSource 512 codes ranks) 24 24 = true := by
  decide +kernel

private theorem rankSourceWindow48 : checkIndexWindow (checkRankSource 512 codes ranks) 48 19 = true := by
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
    change i < 67 at hi
    by_cases hSource0 : i < 24
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 0 24 rankSourceWindow0 (by omega) (by omega)
    by_cases hSource24 : i < 48
    · exact checkIndexWindow_at (checkRankSource 512 codes ranks) 24 24 rankSourceWindow24 (by omega) (by omega)
    exact checkIndexWindow_at (checkRankSource 512 codes ranks) 48 19 rankSourceWindow48 (by omega) (by omega)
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
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 4) (d := 512) 0xb
    (by decide) codeBound_two_four rows
    (vectorIndexedCoefficient codes vectors ranks)
    (vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect)

end Erdos23Certificate90H8Group47
