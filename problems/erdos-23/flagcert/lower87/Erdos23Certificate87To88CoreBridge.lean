import Erdos23Certificate87To88Large
import FlagReplayCorePair
import Erdos23Certificate87To88CoreData

namespace Erdos23Certificate87To88
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option maxRecDepth 18000

private def rows7 : List (ℕ × PairScoredRow 25 6 87 88 0x0) :=
  [
    (767878046000000000000, PairScoredRow.ofCut 0x0 0x3f 0x100010117 0x0),
    (41450398960, PairScoredRow.ofMoment 0x0 [(0x0, 72031), (0x1, 9960), (0x2, 9960), (0x3, -11415), (0x4, 9960), (0x5, -11415), (0x6, -11415), (0x7, -7731), (0x8, 9960), (0x9, -11415), (0xa, -11415), (0xb, -7731), (0xc, -11415), (0xd, -7731), (0xe, -7731), (0xf, 2678), (0x10, 9960), (0x11, -11415), (0x12, -11415), (0x13, -7731), (0x14, -11415), (0x15, -7731), (0x16, -7731), (0x17, 2678), (0x18, -11415), (0x19, -7731), (0x1a, -7731), (0x1b, 2678), (0x1c, -7731), (0x1d, 2678), (0x1e, 2678), (0x1f, -12264), (0x20, 9960), (0x21, -11415), (0x22, -11415), (0x23, -7731), (0x24, -11415), (0x25, -7731), (0x26, -7731), (0x27, 2678), (0x28, -11415), (0x29, -7731), (0x2a, -7731), (0x2b, 2678), (0x2c, -7731), (0x2d, 2678), (0x2e, 2678), (0x2f, -12264), (0x30, -11415), (0x31, -7731), (0x32, -7731), (0x33, 2678), (0x34, -7731), (0x35, 2678), (0x36, 2678), (0x37, -12264), (0x38, -7731), (0x39, 2678), (0x3a, 2678), (0x3b, -12264), (0x3c, 2678), (0x3d, -12264), (0x3e, -12264), (0x3f, -7523)]),
    (12607636200000000000, PairScoredRow.ofUpper 0x0)
  ]

private theorem rowsCorrect7 : rows7.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows7 := by
  simp only [rows7, Erdos23Certificate87To88Core.rows7, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup7 (B : AdjMatrix 8) : score7 B = Erdos23Certificate87To88Core.g7 B := by
  change (EvaluatedRootGroup.prunedPair 0x0 rows7).evaluate B (degreePrunedRootSource B 6 0x0) = _
  exact core_pairScore 0x0 rows7 B _ _ rowsCorrect7

private def rows8 : List (ℕ × PairScoredRow 25 6 87 88 0x1) :=
  [
    (4027521589500000000000, PairScoredRow.ofCut 0x1 0x1d 0x445455700040445 0x0),
    (1363952332200, PairScoredRow.ofMoment 0x1 [(0x1, -44212), (0x2, 44212), (0x5, -27283), (0x6, 27283), (0x9, -27283), (0xa, 27283), (0xd, -455), (0xe, 455), (0x11, -27283), (0x12, 27283), (0x15, -455), (0x16, 455), (0x19, -455), (0x1a, 455), (0x1d, 2397), (0x1e, -2397), (0x21, -27283), (0x22, 27283), (0x25, -455), (0x26, 455), (0x29, -455), (0x2a, 455), (0x2d, 2397), (0x2e, -2397), (0x31, -455), (0x32, 455), (0x35, 2397), (0x36, -2397), (0x39, 2397), (0x3a, -2397), (0x3d, -6603), (0x3e, 6603)]),
    (3777251661000000000000, PairScoredRow.ofCut 0x1 0x0 0x7777777677767660 0x0),
    (127176148500000000000, PairScoredRow.ofCut 0x1 0x3f 0x1011101111111 0x0),
    (73567015863000, PairScoredRow.ofMoment 0x1 [(0x0, 5055), (0x1, -2554), (0x2, -2554), (0x4, 878), (0x5, -2211), (0x6, -2211), (0x8, 878), (0x9, -2211), (0xa, -2211), (0xc, 941), (0xd, -3), (0xe, -3), (0x10, 878), (0x11, -2211), (0x12, -2211), (0x14, 941), (0x15, -3), (0x16, -3), (0x18, 941), (0x19, -3), (0x1a, -3), (0x1c, 1107), (0x1d, 689), (0x1e, 689), (0x20, 878), (0x21, -2211), (0x22, -2211), (0x24, 941), (0x25, -3), (0x26, -3), (0x28, 941), (0x29, -3), (0x2a, -3), (0x2c, 1107), (0x2d, 689), (0x2e, 689), (0x30, 941), (0x31, -3), (0x32, -3), (0x34, 1107), (0x35, 689), (0x36, 689), (0x38, 1107), (0x39, 689), (0x3a, 689), (0x3c, -1481), (0x3d, -1224), (0x3e, -1224)])
  ]

private theorem rowsCorrect8 : rows8.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows8 := by
  simp only [rows8, Erdos23Certificate87To88Core.rows8, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup8 (B : AdjMatrix 8) : score8 B = Erdos23Certificate87To88Core.g8 B := by
  change (EvaluatedRootGroup.prunedPair 0x1 rows8).evaluate B (degreePrunedRootSource B 6 0x1) = _
  exact core_pairScore 0x1 rows8 B _ _ rowsCorrect8

private def rows9 : List (ℕ × PairScoredRow 25 6 87 88 0x3) :=
  [
    (1889785182000000000000, PairScoredRow.ofCut 0x3 0x2 0x5753535253525212 0x0),
    (5365218822000000000000, PairScoredRow.ofCut 0x3 0x3f 0x100010117 0x0),
    (4078467534000000000000, PairScoredRow.ofCut 0x3 0x39 0x40405440545455 0x0),
    (735653742000000000000, PairScoredRow.ofCut 0x3 0x3b 0x11111111111151 0x0),
    (1381793202000000000000, PairScoredRow.ofCut 0x3 0x3f 0x1010101010115 0x0),
    (133161348000000000000, PairScoredRow.ofCut 0x3 0x3d 0x404040504050545 0x0),
    (1527736116000000000000, PairScoredRow.ofUpper 0x3),
    (26593830432000, PairScoredRow.ofMoment 0x3 [(0x0, -4337), (0x1, -2761), (0x2, 154), (0x4, 154), (0x6, -1704), (0x8, -369), (0x9, -1020), (0xa, 1965), (0xc, 1965), (0xe, 445), (0x10, -369), (0x11, -1020), (0x12, 1965), (0x14, 1965), (0x16, 445), (0x18, 235), (0x19, 911), (0x1a, 410), (0x1c, 410), (0x1e, 2639), (0x20, -369), (0x21, -1020), (0x22, 1965), (0x24, 1965), (0x26, 445), (0x28, 235), (0x29, 911), (0x2a, 410), (0x2c, 410), (0x2e, 2639), (0x30, 235), (0x31, 911), (0x32, 410), (0x34, 410), (0x36, 2639), (0x38, 380), (0x39, 2114), (0x3a, 6), (0x3c, 6), (0x3e, 3763)]),
    (203926876615200, PairScoredRow.ofMoment 0x3 [(0x0, 2550), (0x1, 2696), (0x2, -1700), (0x4, -1700), (0x6, -3040), (0x8, 3657), (0x9, 39), (0xa, -1358), (0xc, -1358), (0xe, -329), (0x10, 3657), (0x11, 39), (0x12, -1358), (0x14, -1358), (0x16, -329), (0x18, 269), (0x19, -1395), (0x1a, -328), (0x1c, -328), (0x1e, -1275), (0x20, 3657), (0x21, 39), (0x22, -1358), (0x24, -1358), (0x26, -329), (0x28, 269), (0x29, -1395), (0x2a, -328), (0x2c, -328), (0x2e, -1275), (0x30, 269), (0x31, -1395), (0x32, -328), (0x34, -328), (0x36, -1275), (0x38, 1442), (0x39, -854), (0x3a, -215), (0x3c, -215), (0x3e, -2282)]),
    (223943787247200, PairScoredRow.ofMoment 0x3 [(0x0, -2902), (0x1, -1709), (0x2, 2153), (0x4, 2153), (0x6, 3724), (0x8, -2106), (0x9, -882), (0xa, 2229), (0xc, 2229), (0xe, 28), (0x10, -2106), (0x11, -882), (0x12, 2229), (0x14, 2229), (0x16, 28), (0x18, -1408), (0x19, -775), (0x1a, 536), (0x1c, 536), (0x1e, 1545), (0x20, -2106), (0x21, -882), (0x22, 2229), (0x24, 2229), (0x26, 28), (0x28, -1408), (0x29, -775), (0x2a, 536), (0x2c, 536), (0x2e, 1545), (0x30, -1408), (0x31, -775), (0x32, 536), (0x34, 536), (0x36, 1545), (0x38, 207), (0x39, -705), (0x3a, -646), (0x3c, -646), (0x3e, 1435)]),
    (417561037651200, PairScoredRow.ofMoment 0x3 [(0x2, 2937), (0x4, -2937), (0xa, 2686), (0xc, -2686), (0x12, 2686), (0x14, -2686), (0x1a, 2306), (0x1c, -2306), (0x22, 2686), (0x24, -2686), (0x2a, 2306), (0x2c, -2306), (0x32, 2306), (0x34, -2306), (0x3a, 1946), (0x3c, -1946)]),
    (113242812000000000000, PairScoredRow.ofCut 0x3 0x4 0x4746464646464646 0x0)
  ]

private theorem rowsCorrect9 : rows9.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows9 := by
  simp only [rows9, Erdos23Certificate87To88Core.rows9, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup9 (B : AdjMatrix 8) : score9 B = Erdos23Certificate87To88Core.g9 B := by
  change (EvaluatedRootGroup.prunedPair 0x3 rows9).evaluate B (degreePrunedRootSource B 6 0x3) = _
  exact core_pairScore 0x3 rows9 B _ _ rowsCorrect9

private def rows10 : List (ℕ × PairScoredRow 25 6 87 88 0xb) :=
  [
    (303489090000000000000, PairScoredRow.ofCut 0xb 0xe 0x1557011701170002 0x0),
    (414732684000000000000, PairScoredRow.ofCut 0xb 0x1e 0x117155700000003 0x0),
    (135552612000000000000, PairScoredRow.ofCut 0xb 0x33 0x1000511051105551 0x0),
    (608646000000000000000, PairScoredRow.ofUpper 0xb),
    (286569910348800, PairScoredRow.ofMoment 0xb [(0x0, 2851), (0x1, 3264), (0x2, 2062), (0x4, 2062), (0x6, 688), (0x8, 2062), (0xa, 688), (0xc, 688), (0xe, -225), (0x10, -1363), (0x11, -1827), (0x12, -579), (0x14, -579), (0x16, -1437), (0x18, -579), (0x1a, -1437), (0x1c, -1437), (0x1e, 234), (0x20, -1363), (0x21, -1827), (0x22, -579), (0x24, -579), (0x26, -1437), (0x28, -579), (0x2a, -1437), (0x2c, -1437), (0x2e, 234), (0x30, -1192), (0x31, -3886), (0x32, -1183), (0x34, -1183), (0x36, -2445), (0x38, -1183), (0x3a, -2445), (0x3c, -2445), (0x3e, -1851)]),
    (185547544245600, PairScoredRow.ofMoment 0xb [(0x0, 4348), (0x1, -1306), (0x2, 1149), (0x4, 1149), (0x6, 1614), (0x8, 1149), (0xa, 1614), (0xc, 1614), (0xe, 483), (0x10, 1633), (0x11, -1875), (0x12, -53), (0x14, -53), (0x16, -408), (0x18, -53), (0x1a, -408), (0x1c, -408), (0x1e, -1737), (0x20, 1633), (0x21, -1875), (0x22, -53), (0x24, -53), (0x26, -408), (0x28, -53), (0x2a, -408), (0x2c, -408), (0x2e, -1737), (0x30, -471), (0x31, -4036), (0x32, -1130), (0x34, -1130), (0x36, -2633), (0x38, -1130), (0x3a, -2633), (0x3c, -2633), (0x3e, -2616)]),
    (22319724748800, PairScoredRow.ofMoment 0xb [(0x0, -2065), (0x1, 1095), (0x2, 2727), (0x4, 2727), (0x6, -1050), (0x8, 2727), (0xa, -1050), (0xc, -1050), (0xe, 3454), (0x10, -2828), (0x11, -1612), (0x12, 462), (0x14, 462), (0x16, -336), (0x18, 462), (0x1a, -336), (0x1c, -336), (0x1e, 2399), (0x20, -2828), (0x21, -1612), (0x22, 462), (0x24, 462), (0x26, -336), (0x28, 462), (0x2a, -336), (0x2c, -336), (0x2e, 2399), (0x30, 1210), (0x31, -1432), (0x32, -1807), (0x34, -1807), (0x36, -1210), (0x38, -1807), (0x3a, -1210), (0x3c, -1210), (0x3e, 2149)]),
    (41460994094400, PairScoredRow.ofMoment 0xb [(0x0, -4366), (0x1, -1769), (0x2, -601), (0x4, -601), (0x6, -516), (0x8, -601), (0xa, -516), (0xc, -516), (0xe, -2210), (0x10, 731), (0x11, -77), (0x12, 1361), (0x14, 1361), (0x16, 633), (0x18, 1361), (0x1a, 633), (0x1c, 633), (0x1e, 2221), (0x20, 731), (0x21, -77), (0x22, 1361), (0x24, 1361), (0x26, 633), (0x28, 1361), (0x2a, 633), (0x2c, 633), (0x2e, 2221), (0x30, -797), (0x31, 1671), (0x32, -137), (0x34, -137), (0x36, 2774), (0x38, -137), (0x3a, 2774), (0x3c, 2774), (0x3e, 4474)]),
    (96827882601600, PairScoredRow.ofMoment 0xb [(0x0, -3192), (0x1, -2650), (0x2, -1901), (0x4, -1901), (0x6, -134), (0x8, -1901), (0xa, -134), (0xc, -134), (0xe, -1223), (0x10, 916), (0x11, 981), (0x12, 1000), (0x14, 1000), (0x16, 196), (0x18, 1000), (0x1a, 196), (0x1c, 196), (0x1e, 882), (0x20, 916), (0x21, 981), (0x22, 1000), (0x24, 1000), (0x26, 196), (0x28, 1000), (0x2a, 196), (0x2c, 196), (0x2e, 882), (0x30, 93), (0x31, 3760), (0x32, 2318), (0x34, 2318), (0x36, 2724), (0x38, 2318), (0x3a, 2724), (0x3c, 2724), (0x3e, 2549)])
  ]

private theorem rowsCorrect10 : rows10.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows10 := by
  simp only [rows10, Erdos23Certificate87To88Core.rows10, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup10 (B : AdjMatrix 8) : score10 B = Erdos23Certificate87To88Core.g10 B := by
  change (EvaluatedRootGroup.prunedPair 0xb rows10).evaluate B (degreePrunedRootSource B 6 0xb) = _
  exact core_pairScore 0xb rows10 B _ _ rowsCorrect10

private def rows11 : List (ℕ × PairScoredRow 25 6 87 88 0xc) :=
  [
    (2919146899500000000000, PairScoredRow.ofCut 0xc 0x0 0x153f153e153e1428 0x0),
    (12848953509000000000000, PairScoredRow.ofCut 0xc 0x3 0x1537153115311110 0x0),
    (927423801000000000000, PairScoredRow.ofCut 0xc 0x3f 0x1010301030103 0x0),
    (2939693575500000000000, PairScoredRow.ofCut 0xc 0x2 0x153b153a153a1122 0x0),
    (9595202841000, PairScoredRow.ofMoment 0xc [(0x0, 5378), (0x1, -300), (0x2, -300), (0x3, -2723), (0x4, -300), (0x5, -2723), (0x8, -300), (0xa, -2723), (0xc, -2723), (0x10, 110), (0x11, -538), (0x12, -538), (0x13, -632), (0x14, -538), (0x15, -632), (0x18, -538), (0x1a, -632), (0x1c, -632), (0x20, 110), (0x21, -538), (0x22, -538), (0x23, -632), (0x24, -538), (0x25, -632), (0x28, -538), (0x2a, -632), (0x2c, -632), (0x30, 945), (0x31, 2561), (0x32, 2561), (0x33, -1447), (0x34, 2561), (0x35, -1447), (0x38, 2561), (0x3a, -1447), (0x3c, -1447)]),
    (150208937888400, PairScoredRow.ofMoment 0xc [(0x0, -3532), (0x1, 1277), (0x2, 1277), (0x3, 2363), (0x4, 1277), (0x5, 2363), (0x8, 1277), (0xa, 2363), (0xc, 2363), (0x10, 2055), (0x11, 735), (0x12, 735), (0x13, -649), (0x14, 735), (0x15, -649), (0x18, 735), (0x1a, -649), (0x1c, -649), (0x20, 2055), (0x21, 735), (0x22, 735), (0x23, -649), (0x24, 735), (0x25, -649), (0x28, 735), (0x2a, -649), (0x2c, -649), (0x30, -4101), (0x31, -2465), (0x32, -2465), (0x33, -591), (0x34, -2465), (0x35, -591), (0x38, -2465), (0x3a, -591), (0x3c, -591)]),
    (90805235103000, PairScoredRow.ofMoment 0xc [(0x0, -4696), (0x1, 478), (0x2, 478), (0x3, 3556), (0x4, 478), (0x5, 3556), (0x8, 478), (0xa, 3556), (0xc, 3556), (0x10, -1048), (0x11, 1230), (0x12, 1230), (0x13, -339), (0x14, 1230), (0x15, -339), (0x18, 1230), (0x1a, -339), (0x1c, -339), (0x20, -1048), (0x21, 1230), (0x22, 1230), (0x23, -339), (0x24, 1230), (0x25, -339), (0x28, 1230), (0x2a, -339), (0x2c, -339), (0x30, -518), (0x31, -1636), (0x32, -1636), (0x33, 248), (0x34, -1636), (0x35, 248), (0x38, -1636), (0x3a, 248), (0x3c, 248)])
  ]

private theorem rowsCorrect11 : rows11.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows11 := by
  simp only [rows11, Erdos23Certificate87To88Core.rows11, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup11 (B : AdjMatrix 8) : score11 B = Erdos23Certificate87To88Core.g11 B := by
  change (EvaluatedRootGroup.prunedPair 0xc rows11).evaluate B (degreePrunedRootSource B 6 0xc) = _
  exact core_pairScore 0xc rows11 B _ _ rowsCorrect11

private def rows12 : List (ℕ × PairScoredRow 25 6 87 88 0xd) :=
  [
    (548060814000000000000, PairScoredRow.ofCut 0xd 0x3d 0x5001500150015 0x0),
    (1629938826000000000000, PairScoredRow.ofCut 0xd 0xc 0x427042604260426 0x0),
    (1706959620000000000000, PairScoredRow.ofCut 0xd 0x3d 0x4000500050415 0x0),
    (6199260948000000000000, PairScoredRow.ofCut 0xd 0xc 0x537042704270006 0x0),
    (4800059604000000000000, PairScoredRow.ofCut 0xd 0x33 0x1111111111111111 0x0),
    (1439391474000000000000, PairScoredRow.ofCut 0xd 0x35 0x150015001515 0x0),
    (8880192792000000000000, PairScoredRow.ofCut 0xd 0x3a 0x20003200321033 0x0),
    (520950983565600, PairScoredRow.ofMoment 0xd [(0x1, -4251), (0x2, 4251), (0x4, -1541), (0x5, -2428), (0x8, 1541), (0xa, 2428), (0x11, -616), (0x12, 616), (0x14, 1545), (0x15, -1515), (0x18, -1545), (0x1a, 1515), (0x21, -616), (0x22, 616), (0x24, 1545), (0x25, -1515), (0x28, -1545), (0x2a, 1515), (0x31, -1841), (0x32, 1841), (0x34, 416), (0x35, -3157), (0x38, -416), (0x3a, 3157)]),
    (32212642600800, PairScoredRow.ofMoment 0xd [(0x0, 3357), (0x1, 2846), (0x2, 2846), (0x4, -1148), (0x5, 48), (0x8, -1148), (0xa, 48), (0xc, -3649), (0x10, 378), (0x11, 638), (0x12, 638), (0x14, -740), (0x15, -1760), (0x18, -740), (0x1a, -1760), (0x1c, -1135), (0x20, 378), (0x21, 638), (0x22, 638), (0x24, -740), (0x25, -1760), (0x28, -740), (0x2a, -1760), (0x2c, -1135), (0x30, 688), (0x31, -43), (0x32, -43), (0x34, -2115), (0x35, -2467), (0x38, -2115), (0x3a, -2467), (0x3c, -3988)]),
    (404293030315200, PairScoredRow.ofMoment 0xd [(0x10, -2856), (0x11, -2329), (0x12, -2329), (0x14, -2544), (0x15, -2807), (0x18, -2544), (0x1a, -2807), (0x1c, -1513), (0x20, 2856), (0x21, 2329), (0x22, 2329), (0x24, 2544), (0x25, 2807), (0x28, 2544), (0x2a, 2807), (0x2c, 1513)]),
    (400310411191200, PairScoredRow.ofMoment 0xd [(0x0, 2573), (0x1, 2522), (0x2, 2522), (0x4, 1510), (0x5, 1453), (0x8, 1510), (0xa, 1453), (0xc, -1222), (0x10, -329), (0x11, -328), (0x12, -328), (0x14, -1584), (0x15, -1005), (0x18, -1584), (0x1a, -1005), (0x1c, -1428), (0x20, -329), (0x21, -328), (0x22, -328), (0x24, -1584), (0x25, -1005), (0x28, -1584), (0x2a, -1005), (0x2c, -1428), (0x30, -2013), (0x31, -1817), (0x32, -1817), (0x34, -2277), (0x35, -3271), (0x38, -2277), (0x3a, -3271), (0x3c, -3025)]),
    (8534200284000, PairScoredRow.ofMoment 0xd [(0x0, 4766), (0x1, 2760), (0x2, 2760), (0x4, -3626), (0x5, -1476), (0x8, -3626), (0xa, -1476), (0xc, -745), (0x10, -1428), (0x11, -36), (0x12, -36), (0x14, -343), (0x15, -462), (0x18, -343), (0x1a, -462), (0x1c, -949), (0x20, -1428), (0x21, -36), (0x22, -36), (0x24, -343), (0x25, -462), (0x28, -343), (0x2a, -462), (0x2c, -949), (0x30, -793), (0x31, -754), (0x32, -754), (0x34, 1211), (0x35, -1386), (0x38, 1211), (0x3a, -1386), (0x3c, -3884)])
  ]

private theorem rowsCorrect12 : rows12.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows12 := by
  simp only [rows12, Erdos23Certificate87To88Core.rows12, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup12 (B : AdjMatrix 8) : score12 B = Erdos23Certificate87To88Core.g12 B := by
  change (EvaluatedRootGroup.prunedPair 0xd rows12).evaluate B (degreePrunedRootSource B 6 0xd) = _
  exact core_pairScore 0xd rows12 B _ _ rowsCorrect12

private def rows13 : List (ℕ × PairScoredRow 25 6 87 88 0x1e) :=
  [
    (558533201400, PairScoredRow.ofMoment 0x1e [(0x1, 42346), (0x2, 42346), (0x3, 8200), (0x4, -42346), (0x8, -42346), (0xc, -8200), (0x11, 9330), (0x12, 9330), (0x13, -17266), (0x14, -9330), (0x18, -9330), (0x1c, 17266), (0x21, 9330), (0x22, 9330), (0x23, -17266), (0x24, -9330), (0x28, -9330), (0x2c, 17266), (0x31, 13401), (0x32, 13401), (0x33, -6545), (0x34, -13401), (0x38, -13401), (0x3c, 6545)]),
    (923117251500000000000, PairScoredRow.ofCut 0x1e 0x1c 0xf111f0008000e 0x0),
    (806476975200, PairScoredRow.ofMoment 0x1e [(0x10, 27579), (0x11, 29362), (0x12, 29362), (0x13, 19885), (0x14, 29362), (0x18, 29362), (0x1c, 19885), (0x20, -27579), (0x21, -29362), (0x22, -29362), (0x23, -19885), (0x24, -29362), (0x28, -29362), (0x2c, -19885)]),
    (2571034419000000000000, PairScoredRow.ofUpper 0x1e),
    (1931944747500000000000, PairScoredRow.ofCut 0x1e 0x1c 0xf011f0008000e 0x1),
    (624933778500000000000, PairScoredRow.ofCut 0x1e 0x35 0x1040104110d 0x0),
    (414733225500000000000, PairScoredRow.ofCut 0x1e 0x3b 0x10001100111015 0x0),
    (157276024518600, PairScoredRow.ofMoment 0x1e [(0x0, 5937), (0x1, 580), (0x2, 580), (0x3, -1092), (0x4, 580), (0x8, 580), (0xc, -1092), (0x10, 168), (0x11, -630), (0x12, -630), (0x13, -2220), (0x14, -630), (0x18, -630), (0x1c, -2220), (0x20, 168), (0x21, -630), (0x22, -630), (0x23, -2220), (0x24, -630), (0x28, -630), (0x2c, -2220), (0x30, -1569), (0x31, 933), (0x32, 933), (0x33, -4007), (0x34, 933), (0x38, 933), (0x3c, -4007)]),
    (30908559956400, PairScoredRow.ofMoment 0x1e [(0x0, -1255), (0x1, -443), (0x2, -443), (0x3, -4425), (0x4, -443), (0x8, -443), (0xc, -4425), (0x10, 3985), (0x11, 922), (0x12, 922), (0x13, -718), (0x14, 922), (0x18, 922), (0x1c, -718), (0x20, 3985), (0x21, 922), (0x22, 922), (0x23, -718), (0x24, 922), (0x28, 922), (0x2c, -718), (0x30, -392), (0x31, -1292), (0x32, -1292), (0x33, 2348), (0x34, -1292), (0x38, -1292), (0x3c, 2348)]),
    (192026531127600, PairScoredRow.ofMoment 0x1e [(0x1, 3367), (0x2, 3367), (0x3, -14), (0x4, -3367), (0x8, -3367), (0xc, 14), (0x11, 851), (0x12, 851), (0x13, -1042), (0x14, -851), (0x18, -851), (0x1c, 1042), (0x21, 851), (0x22, 851), (0x23, -1042), (0x24, -851), (0x28, -851), (0x2c, 1042), (0x31, -152), (0x32, -152), (0x33, 4714), (0x34, 152), (0x38, 152), (0x3c, -4714)]),
    (6936022627200, PairScoredRow.ofMoment 0x1e [(0x1, 1516), (0x2, 1516), (0x3, -2990), (0x4, -1516), (0x8, -1516), (0xc, 2990), (0x11, -1248), (0x12, -1248), (0x13, 868), (0x14, 1248), (0x18, 1248), (0x1c, -868), (0x21, -1248), (0x22, -1248), (0x23, 868), (0x24, 1248), (0x28, 1248), (0x2c, -868), (0x31, 44), (0x32, 44), (0x33, 5360), (0x34, -44), (0x38, -44), (0x3c, -5360)])
  ]

private theorem rowsCorrect13 : rows13.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows13 := by
  simp only [rows13, Erdos23Certificate87To88Core.rows13, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup13 (B : AdjMatrix 8) : score13 B = Erdos23Certificate87To88Core.g13 B := by
  change (EvaluatedRootGroup.prunedPair 0x1e rows13).evaluate B (degreePrunedRootSource B 6 0x1e) = _
  exact core_pairScore 0x1e rows13 B _ _ rowsCorrect13

private def rows14 : List (ℕ × PairScoredRow 25 6 87 88 0x4b) :=
  [
    (12755972400, PairScoredRow.ofMoment 0x4b [(0x0, 14421), (0x1, -39989), (0x2, 10042), (0x4, 10042), (0x6, -6539), (0x8, 10042), (0xa, -6539), (0xc, -6539), (0xe, -8358), (0x10, 10042), (0x12, -6539), (0x14, -6539), (0x16, -8358), (0x18, -6539), (0x1a, -8358), (0x1c, -8358), (0x1e, -19688), (0x20, 75103), (0x21, -4912), (0x22, -3913), (0x24, -3913), (0x26, 26), (0x28, -3913), (0x2a, 26), (0x2c, 26), (0x2e, 16162), (0x30, -3913), (0x32, 26), (0x34, 26), (0x36, 16162), (0x38, 26), (0x3a, 16162), (0x3c, 16162), (0x3e, 9757)]),
    (471526287000000000000, PairScoredRow.ofCut 0x4b 0x1e 0x115155700000002 0x0),
    (271823271600, PairScoredRow.ofMoment 0x4b [(0x0, -2535), (0x1, 50920), (0x2, -3403), (0x4, -3403), (0x6, 7365), (0x8, -3403), (0xa, 7365), (0xc, 7365), (0xe, 13039), (0x10, -3403), (0x12, 7365), (0x14, 7365), (0x16, 13039), (0x18, 7365), (0x1a, 13039), (0x1c, 13039), (0x1e, -39948), (0x20, -48536), (0x21, -10483), (0x22, -15664), (0x24, -15664), (0x26, -10952), (0x28, -15664), (0x2a, -10952), (0x2c, -10952), (0x2e, -9759), (0x30, -15664), (0x32, -10952), (0x34, -10952), (0x36, -9759), (0x38, -10952), (0x3a, -9759), (0x3c, -9759), (0x3e, -14331)]),
    (1065026532000000000000, PairScoredRow.ofUpper 0x4b),
    (7199824062000, PairScoredRow.ofMoment 0x4b [(0x0, 4790), (0x1, 1189), (0x2, 1314), (0x4, 1314), (0x6, -913), (0x8, 1314), (0xa, -913), (0xc, -913), (0xe, -634), (0x10, 1314), (0x12, -913), (0x14, -913), (0x16, -634), (0x18, -913), (0x1a, -634), (0x1c, -634), (0x1e, -830), (0x20, 3677), (0x21, -2312), (0x22, -739), (0x24, -739), (0x26, -2405), (0x28, -739), (0x2a, -2405), (0x2c, -2405), (0x2e, 831), (0x30, -739), (0x32, -2405), (0x34, -2405), (0x36, 831), (0x38, -2405), (0x3a, 831), (0x3c, 831), (0x3e, -1709)]),
    (325818384000000000000, PairScoredRow.ofCut 0x4b 0x31 0x4000555440005555 0x0),
    (1824485697000000000000, PairScoredRow.ofCut 0x4b 0x21 0x5440400055555554 0x1),
    (10048019614800, PairScoredRow.ofMoment 0x4b [(0x0, -333), (0x1, 4957), (0x2, -1209), (0x4, -1209), (0x6, -1476), (0x8, -1209), (0xa, -1476), (0xc, -1476), (0xe, -969), (0x10, -1209), (0x12, -1476), (0x14, -1476), (0x16, -969), (0x18, -1476), (0x1a, -969), (0x1c, -969), (0x1e, -2105), (0x20, 2431), (0x21, 4906), (0x22, 374), (0x24, 374), (0x26, -1311), (0x28, 374), (0x2a, -1311), (0x2c, -1311), (0x2e, -1166), (0x30, 374), (0x32, -1311), (0x34, -1311), (0x36, -1166), (0x38, -1311), (0x3a, -1166), (0x3c, -1166), (0x3e, -1391)]),
    (89175926817600, PairScoredRow.ofMoment 0x4b [(0x0, -4224), (0x1, 1343), (0x2, -2285), (0x4, -2285), (0x6, 230), (0x8, -2285), (0xa, 230), (0xc, 230), (0xe, 1199), (0x10, -2285), (0x12, 230), (0x14, 230), (0x16, 1199), (0x18, 230), (0x1a, 1199), (0x1c, 1199), (0x1e, -714), (0x20, 40), (0x21, 6576), (0x22, -213), (0x24, -213), (0x26, 1108), (0x28, -213), (0x2a, 1108), (0x2c, 1108), (0x2e, -457), (0x30, -213), (0x32, 1108), (0x34, 1108), (0x36, -457), (0x38, 1108), (0x3a, -457), (0x3c, -457), (0x3e, -1122)])
  ]

private theorem rowsCorrect14 : rows14.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows14 := by
  simp only [rows14, Erdos23Certificate87To88Core.rows14, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup14 (B : AdjMatrix 8) : score14 B = Erdos23Certificate87To88Core.g14 B := by
  change (EvaluatedRootGroup.prunedPair 0x4b rows14).evaluate B (degreePrunedRootSource B 6 0x4b) = _
  exact core_pairScore 0x4b rows14 B _ _ rowsCorrect14

private def rows15 : List (ℕ × PairScoredRow 25 6 87 88 0x4c) :=
  [
    (2082972888000000000000, PairScoredRow.ofCut 0x4c 0x3e 0x20001012b 0x0),
    (6224681124000000000000, PairScoredRow.ofCut 0x4c 0x3f 0x100010117 0x0),
    (8761389858000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xe0004042f 0x0),
    (320500854000000000000, PairScoredRow.ofCut 0x4c 0x1a 0x1010103b0010103a 0x0),
    (5408961192000000000000, PairScoredRow.ofUpper 0x4c),
    (301325256000000000000, PairScoredRow.ofCut 0x4c 0xa 0x1515103b10110032 0x0),
    (2640280356000000000000, PairScoredRow.ofCut 0x4c 0x8 0x1515003e1415002a 0x0),
    (30685971016800, PairScoredRow.ofMoment 0x4c [(0x2, 4560), (0x3, -555), (0x4, -4560), (0x5, 555), (0xa, 152), (0xc, -152), (0x12, 152), (0x14, -152), (0x1a, 4613), (0x1c, -4613), (0x22, 1605), (0x23, 2202), (0x24, -1605), (0x25, -2202), (0x2a, -73), (0x2c, 73), (0x32, -73), (0x34, 73), (0x3a, 367), (0x3c, -367)]),
    (253255527057600, PairScoredRow.ofMoment 0x4c [(0x0, -4008), (0x1, 6277), (0x2, 2415), (0x3, 1796), (0x4, 2415), (0x5, 1796), (0x8, 119), (0xa, -157), (0xc, -157), (0x10, 119), (0x12, -157), (0x14, -157), (0x18, -934), (0x1a, 331), (0x1c, 331), (0x20, -2350), (0x21, 2597), (0x22, -420), (0x23, 664), (0x24, -420), (0x25, 664), (0x28, -1317), (0x2a, -1262), (0x2c, -1262), (0x30, -1317), (0x32, -1262), (0x34, -1262), (0x38, -1124), (0x3a, -550), (0x3c, -550)]),
    (63702287532000, PairScoredRow.ofMoment 0x4c [(0x0, 3510), (0x1, 1184), (0x2, -2260), (0x3, 2161), (0x4, -2260), (0x5, 2161), (0x8, -1261), (0xa, -529), (0xc, -529), (0x10, -1261), (0x12, -529), (0x14, -529), (0x18, 963), (0x1a, -2171), (0x1c, -2171), (0x20, -2175), (0x21, -2343), (0x22, -2162), (0x23, 2218), (0x24, -2162), (0x25, 2218), (0x28, 792), (0x2a, -1236), (0x2c, -1236), (0x30, 792), (0x32, -1236), (0x34, -1236), (0x38, -1101), (0x3a, -2653), (0x3c, -2653)]),
    (44213276325600, PairScoredRow.ofMoment 0x4c [(0x0, -2940), (0x1, 5449), (0x2, 1955), (0x3, 2908), (0x4, 1955), (0x5, 2908), (0x8, -1174), (0xa, 186), (0xc, 186), (0x10, -1174), (0x12, 186), (0x14, 186), (0x18, -1224), (0x1a, -1098), (0x1c, -1098), (0x20, -2115), (0x21, 1878), (0x22, -372), (0x23, 1596), (0x24, -372), (0x25, 1596), (0x28, -1963), (0x2a, -1105), (0x2c, -1105), (0x30, -1963), (0x32, -1105), (0x34, -1105), (0x38, -280), (0x3a, -1461), (0x3c, -1461)]),
    (136871086226400, PairScoredRow.ofMoment 0x4c [(0x0, -5370), (0x1, 1235), (0x2, 1031), (0x3, 1220), (0x4, 1031), (0x5, 1220), (0x8, 1853), (0xa, 771), (0xc, 771), (0x10, 1853), (0x12, 771), (0x14, 771), (0x18, 3589), (0x1a, 677), (0x1c, 677), (0x20, -4810), (0x21, 2771), (0x22, 683), (0x23, -1203), (0x24, 683), (0x25, -1203), (0x28, 40), (0x2a, -433), (0x2c, -433), (0x30, 40), (0x32, -433), (0x34, -433), (0x38, 1047), (0x3a, 1582), (0x3c, 1582)]),
    (43081570756800, PairScoredRow.ofMoment 0x4c [(0x0, 1410), (0x1, 3977), (0x2, 2703), (0x3, 1241), (0x4, 2703), (0x5, 1241), (0x8, 8), (0xa, -760), (0xc, -760), (0x10, 8), (0x12, -760), (0x14, -760), (0x18, -183), (0x1a, 270), (0x1c, 270), (0x20, -534), (0x21, 1409), (0x22, -1142), (0x23, -1171), (0x24, -1142), (0x25, -1171), (0x28, -2842), (0x2a, -1350), (0x2c, -1350), (0x30, -2842), (0x32, -1350), (0x34, -1350), (0x38, -3686), (0x3a, -2946), (0x3c, -2946)]),
    (546826194000000000000, PairScoredRow.ofCut 0x4c 0x1 0x1515153c15141414 0x0),
    (101104443705600, PairScoredRow.ofMoment 0x4c [(0x0, -6524), (0x1, 2046), (0x2, 1727), (0x3, 1658), (0x4, 1727), (0x5, 1658), (0x8, 340), (0xa, 443), (0xc, 443), (0x10, 340), (0x12, 443), (0x14, 443), (0x18, -2440), (0x1a, 913), (0x1c, 913), (0x20, -4249), (0x21, 1449), (0x22, 894), (0x23, 1741), (0x24, 894), (0x25, 1741), (0x28, 362), (0x2a, -47), (0x2c, -47), (0x30, 362), (0x32, -47), (0x34, -47), (0x38, 1073), (0x3a, 1399), (0x3c, 1399)]),
    (777823596000000000000, PairScoredRow.ofCut 0x4c 0x2f 0x15001500150015 0x0),
    (111930548544000, PairScoredRow.ofMoment 0x4c [(0x2, -4090), (0x3, 1609), (0x4, 4090), (0x5, -1609), (0xa, -824), (0xc, 824), (0x12, -824), (0x14, 824), (0x1a, -3721), (0x1c, 3721), (0x22, -3315), (0x23, -1271), (0x24, 3315), (0x25, 1271), (0x2a, 463), (0x2c, -463), (0x32, 463), (0x34, -463), (0x3a, -1563), (0x3c, 1563)])
  ]

private theorem rowsCorrect15 : rows15.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows15 := by
  simp only [rows15, Erdos23Certificate87To88Core.rows15, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup15 (B : AdjMatrix 8) : score15 B = Erdos23Certificate87To88Core.g15 B := by
  change (EvaluatedRootGroup.prunedPair 0x4c rows15).evaluate B (degreePrunedRootSource B 6 0x4c) = _
  exact core_pairScore 0x4c rows15 B _ _ rowsCorrect15

private def rows16 : List (ℕ × PairScoredRow 25 6 87 88 0x4d) :=
  [
    (10526954940000000000000, PairScoredRow.ofCut 0x4d 0x3e 0x201010123 0x0),
    (9523013940000000000000, PairScoredRow.ofCut 0x4d 0x3a 0x3200101033 0x0),
    (1103867244000000000000, PairScoredRow.ofCut 0x4d 0x1c 0x404042700040426 0x0),
    (1612140804000000000000, PairScoredRow.ofCut 0x4d 0x12 0x1500153211001522 0x0),
    (2387157264000000000000, PairScoredRow.ofCut 0x4d 0x3e 0x1010301010103 0x0),
    (1890943992000000000000, PairScoredRow.ofUpper 0x4d),
    (5425972956000000000000, PairScoredRow.ofCut 0x4d 0x1a 0x1015153700000032 0x0),
    (854577972000000000000, PairScoredRow.ofCut 0x4d 0x3 0x1515153115111110 0x0),
    (3010666356000000000000, PairScoredRow.ofCut 0x4d 0x35 0x151500001515 0x0),
    (3350576736000000000000, PairScoredRow.ofCut 0x4d 0x23 0x1111111111111111 0x0),
    (843687435916800, PairScoredRow.ofMoment 0x4d [(0x0, -3024), (0x1, -1814), (0x2, 1539), (0x4, -2099), (0x5, 334), (0x8, -1654), (0xa, 872), (0xc, -2000), (0x10, -1654), (0x12, 872), (0x14, -2000), (0x18, 230), (0x1a, 2251), (0x1c, -1635), (0x20, -891), (0x21, 4220), (0x22, 3705), (0x24, -922), (0x25, 1923), (0x28, 638), (0x2a, 2660), (0x2c, 594), (0x30, 638), (0x32, 2660), (0x34, 594), (0x38, -1822), (0x3a, 1201), (0x3c, 762)]),
    (1156838940000000000000, PairScoredRow.ofCut 0x4d 0x35 0x50504001515 0x0),
    (416216367561600, PairScoredRow.ofMoment 0x4d [(0x0, -3848), (0x1, -3622), (0x2, -68), (0x4, -1251), (0x5, -1425), (0x8, -538), (0xa, 1940), (0xc, -651), (0x10, -538), (0x12, 1940), (0x14, -651), (0x18, -340), (0x1a, 2706), (0x1c, 1576), (0x20, -493), (0x21, 1721), (0x22, 2554), (0x24, 69), (0x25, 2677), (0x28, 131), (0x2a, 2978), (0x2c, 939), (0x30, 131), (0x32, 2978), (0x34, 939), (0x38, -638), (0x3a, 2615), (0x3c, 2431)]),
    (681142784428800, PairScoredRow.ofMoment 0x4d [(0x0, -3287), (0x1, -1679), (0x2, -623), (0x4, -1728), (0x5, -115), (0x8, -1548), (0xa, -690), (0xc, -1039), (0x10, -1548), (0x12, -690), (0x14, -1039), (0x18, -2100), (0x1a, 151), (0x1c, -201), (0x20, 1194), (0x21, 3367), (0x22, 2967), (0x24, 1678), (0x25, 3823), (0x28, 1054), (0x2a, 2713), (0x2c, 1828), (0x30, 1054), (0x32, 2713), (0x34, 1828), (0x38, -175), (0x3a, 1969), (0x3c, 2018)])
  ]

private theorem rowsCorrect16 : rows16.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows16 := by
  simp only [rows16, Erdos23Certificate87To88Core.rows16, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup16 (B : AdjMatrix 8) : score16 B = Erdos23Certificate87To88Core.g16 B := by
  change (EvaluatedRootGroup.prunedPair 0x4d rows16).evaluate B (degreePrunedRootSource B 6 0x4d) = _
  exact core_pairScore 0x4d rows16 B _ _ rowsCorrect16

private def rows17 : List (ℕ × PairScoredRow 25 6 87 88 0x56) :=
  [
    (9709051680000000000000, PairScoredRow.ofCut 0x56 0x9 0x1115101d10150014 0x0),
    (412986888000000000000, PairScoredRow.ofCut 0x56 0x3b 0x111100001115 0x0),
    (328097016000000000000, PairScoredRow.ofCut 0x56 0x12 0x1010131a1010121a 0x0),
    (8064381888000000000000, PairScoredRow.ofUpper 0x56),
    (1341408132000000000000, PairScoredRow.ofCut 0x56 0x3c 0xe0004020f 0x0),
    (4459668372000000000000, PairScoredRow.ofCut 0x56 0x4 0x1115030e1105020a 0x0),
    (7572561264000000000000, PairScoredRow.ofCut 0x56 0x4 0x1115020a1115020a 0x0),
    (529466163854400, PairScoredRow.ofMoment 0x56 [(0x0, -2063), (0x1, -3005), (0x2, -3005), (0x3, -1475), (0x4, 930), (0x8, -764), (0x9, -1997), (0xc, 1429), (0x10, -764), (0x12, -1997), (0x14, 1429), (0x18, -1333), (0x1c, 2790), (0x20, 1341), (0x21, 1378), (0x22, 1378), (0x23, 1346), (0x24, 2831), (0x28, 539), (0x29, 2251), (0x2c, 2789), (0x30, 539), (0x32, 2251), (0x34, 2789), (0x38, 2095), (0x3c, 2401)]),
    (82038556411200, PairScoredRow.ofMoment 0x56 [(0x0, 1605), (0x1, 1168), (0x2, 1168), (0x3, -981), (0x4, 850), (0x8, 2597), (0x9, 1039), (0xc, 1958), (0x10, 2597), (0x12, 1039), (0x14, 1958), (0x18, 687), (0x1c, -839), (0x20, -452), (0x21, -852), (0x22, -852), (0x23, -2858), (0x24, -63), (0x28, -3092), (0x29, -2789), (0x2c, -2725), (0x30, -3092), (0x32, -2789), (0x34, -2725), (0x38, -2705), (0x3c, -1362)]),
    (977490978796800, PairScoredRow.ofMoment 0x56 [(0x0, -1472), (0x1, -2370), (0x2, -2370), (0x3, -3596), (0x4, 652), (0x8, 1431), (0x9, -397), (0xc, 1957), (0x10, 1431), (0x12, -397), (0x14, 1957), (0x18, 3025), (0x1c, 3067), (0x20, 1097), (0x21, -1703), (0x22, -1703), (0x23, -2607), (0x24, 82), (0x28, -915), (0x29, 1330), (0x2c, 1410), (0x30, -915), (0x32, 1330), (0x34, 1410), (0x38, 1793), (0x3c, 4051)]),
    (424948712760000, PairScoredRow.ofMoment 0x56 [(0x0, 2232), (0x1, 2427), (0x2, 2427), (0x3, 2691), (0x4, 14), (0x8, 268), (0x9, 1112), (0xc, -881), (0x10, 268), (0x12, 1112), (0x14, -881), (0x18, -1659), (0x1c, -3200), (0x20, -921), (0x21, 661), (0x22, 661), (0x23, 463), (0x24, -1301), (0x28, -1058), (0x29, -2448), (0x2c, -3139), (0x30, -1058), (0x32, -2448), (0x34, -3139), (0x38, -2931), (0x3c, -3563)])
  ]

private theorem rowsCorrect17 : rows17.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows17 := by
  simp only [rows17, Erdos23Certificate87To88Core.rows17, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup17 (B : AdjMatrix 8) : score17 B = Erdos23Certificate87To88Core.g17 B := by
  change (EvaluatedRootGroup.prunedPair 0x56 rows17).evaluate B (degreePrunedRootSource B 6 0x56) = _
  exact core_pairScore 0x56 rows17 B _ _ rowsCorrect17

private def rows18 : List (ℕ × PairScoredRow 25 6 87 88 0x5e) :=
  [
    (602949420000000000000, PairScoredRow.ofCut 0x5e 0x23 0x1111100011151110 0x0),
    (5319704664000000000000, PairScoredRow.ofCut 0x5e 0x23 0x1110100011151110 0x0),
    (1922797188000000000000, PairScoredRow.ofCut 0x5e 0x1c 0x115111f0000000e 0x0),
    (5979316644000000000000, PairScoredRow.ofCut 0x5e 0x33 0x111110001115 0x0),
    (441383148000000000000, PairScoredRow.ofCut 0x5e 0x1c 0x115111f0000000a 0x0),
    (14160623544000000000000, PairScoredRow.ofUpper 0x5e),
    (1236036564000000000000, PairScoredRow.ofCut 0x5e 0x23 0x1110000011151111 0x0),
    (57740515099200, PairScoredRow.ofMoment 0x5e [(0x0, 681), (0x1, -5134), (0x2, 2927), (0x3, 623), (0x4, -984), (0x8, -984), (0xc, 1719), (0x10, -2038), (0x12, 1878), (0x14, 318), (0x18, 318), (0x1c, -2285), (0x20, 1832), (0x21, -883), (0x22, 5822), (0x23, 97), (0x24, 944), (0x28, 944), (0x2c, -954), (0x30, -687), (0x32, 1990), (0x34, 515), (0x38, 515), (0x3c, 731)]),
    (5681864196000000000000, PairScoredRow.ofCut 0x5e 0x36 0x1020100110b 0x0),
    (4063355352000000000000, PairScoredRow.ofCut 0x5e 0x12 0x1000111a1000111a 0x0),
    (413201365891200, PairScoredRow.ofMoment 0x5e [(0x0, -2821), (0x1, 382), (0x2, -3686), (0x3, -2744), (0x4, 1379), (0x8, 1379), (0xc, 819), (0x10, -510), (0x12, -1694), (0x14, 2281), (0x18, 2281), (0x1c, 1861), (0x20, 1037), (0x21, 1382), (0x22, -3359), (0x23, -1651), (0x24, 1178), (0x28, 1178), (0x2c, 4177), (0x30, 224), (0x32, -1915), (0x34, 1838), (0x38, 1838), (0x3c, 1272)]),
    (898424650137600, PairScoredRow.ofMoment 0x5e [(0x0, 842), (0x1, -5418), (0x2, 3047), (0x3, -2033), (0x4, -1090), (0x8, -1090), (0xc, 462), (0x10, -614), (0x12, 1579), (0x14, -481), (0x18, -481), (0x1c, -1060), (0x20, 1597), (0x21, -1517), (0x22, 4497), (0x23, 548), (0x24, 1221), (0x28, 1221), (0x2c, 1141), (0x30, 1511), (0x32, 3693), (0x34, 485), (0x38, 485), (0x3c, 1851)]),
    (208970628494400, PairScoredRow.ofMoment 0x5e [(0x0, 4951), (0x1, 175), (0x2, 3457), (0x3, -2006), (0x4, 502), (0x8, 502), (0xc, -1060), (0x10, 3216), (0x12, -562), (0x14, -2042), (0x18, -2042), (0x1c, -835), (0x20, 1613), (0x21, -805), (0x22, 427), (0x23, -2086), (0x24, -888), (0x28, -888), (0x2c, -2715), (0x30, -690), (0x32, -1894), (0x34, -2062), (0x38, -2062), (0x3c, -2975)]),
    (2312404272000000000000, PairScoredRow.ofCut 0x5e 0x5 0x1105110c1104110c 0x0),
    (24456910694400, PairScoredRow.ofMoment 0x5e [(0x0, -2222), (0x1, 149), (0x2, 1103), (0x3, 1390), (0x4, -2830), (0x8, -2830), (0xc, 265), (0x10, -2765), (0x12, -1398), (0x14, 2615), (0x18, 2615), (0x1c, 183), (0x20, -1860), (0x21, 2106), (0x22, -1370), (0x23, 2999), (0x24, 1837), (0x28, 1837), (0x2c, 3630), (0x30, 1506), (0x32, 2969), (0x34, 487), (0x38, 487), (0x3c, -1502)]),
    (229679087731200, PairScoredRow.ofMoment 0x5e [(0x0, 1975), (0x1, -1492), (0x2, 4756), (0x3, 2457), (0x4, -1271), (0x8, -1271), (0xc, 51), (0x10, -2023), (0x12, -215), (0x14, -2345), (0x18, -2345), (0x1c, -2116), (0x20, 3601), (0x21, -292), (0x22, 4311), (0x23, 2133), (0x24, 87), (0x28, 87), (0x2c, 184), (0x30, -629), (0x32, 510), (0x34, -1337), (0x38, -1337), (0x3c, -1377)])
  ]

private theorem rowsCorrect18 : rows18.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows18 := by
  simp only [rows18, Erdos23Certificate87To88Core.rows18, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup18 (B : AdjMatrix 8) : score18 B = Erdos23Certificate87To88Core.g18 B := by
  change (EvaluatedRootGroup.prunedPair 0x5e rows18).evaluate B (degreePrunedRootSource B 6 0x5e) = _
  exact core_pairScore 0x5e rows18 B _ _ rowsCorrect18

private def rows19 : List (ℕ × PairScoredRow 25 6 87 88 0xde) :=
  [
    (1344278082000000000000, PairScoredRow.ofCut 0xde 0x3 0x1111111111111110 0x0),
    (2623705368000, PairScoredRow.ofMoment 0xde [(0x0, 27112), (0x1, 13354), (0x2, 13354), (0x3, 26887), (0x4, 1336), (0x8, 1336), (0xc, -25542), (0x10, 1336), (0x14, -25542), (0x18, -25542), (0x1c, -18667), (0x20, 13958), (0x21, 22504), (0x22, 22504), (0x23, 7780), (0x24, -8030), (0x28, -8030), (0x2c, -34605), (0x30, -8030), (0x34, -34605), (0x38, -34605), (0x3c, -28636)]),
    (90922300800, PairScoredRow.ofMoment 0xde [(0x4, 18282), (0x8, -26624), (0xc, -13965), (0x10, 8342), (0x14, 44571), (0x18, -30606), (0x24, 41281), (0x28, -60116), (0x2c, 2453), (0x30, 18836), (0x34, -7829), (0x38, 5376)]),
    (190590921600, PairScoredRow.ofMoment 0xde [(0x0, -54693), (0x1, -29491), (0x2, -29491), (0x3, 7795), (0x4, 32515), (0x8, 32515), (0xc, -4565), (0x10, 32515), (0x14, -4565), (0x18, -4565), (0x1c, 34487), (0x20, 21978), (0x21, 8455), (0x22, 8455), (0x23, 2880), (0x24, 6243), (0x28, 6243), (0x2c, 1623), (0x30, 6243), (0x34, 1623), (0x38, 1623), (0x3c, 5088)]),
    (4476586998000000000000, PairScoredRow.ofCut 0xde 0x23 0x1000000011111111 0x0),
    (1852712976000, PairScoredRow.ofMoment 0xde [(0x0, 20520), (0x1, -36421), (0x2, -36421), (0x3, -13479), (0x4, 40406), (0x8, 40406), (0xc, -2628), (0x10, 40406), (0x14, -2628), (0x18, -2628), (0x1c, 2788), (0x20, -18380), (0x21, -20715), (0x22, -20715), (0x23, -11998), (0x24, -11260), (0x28, -11260), (0x2c, -3307), (0x30, -11260), (0x34, -3307), (0x38, -3307), (0x3c, 8037)]),
    (310681485600, PairScoredRow.ofMoment 0xde [(0x4, -26143), (0x8, -2053), (0xc, -56437), (0x10, 28196), (0x14, 4110), (0x18, 52328), (0x24, -31612), (0x28, -2483), (0x2c, -14810), (0x30, 34095), (0x34, 1078), (0x38, 13732)]),
    (550104895200, PairScoredRow.ofMoment 0xde [(0x0, -43457), (0x1, 33970), (0x2, 33970), (0x3, 18034), (0x4, -13343), (0x8, -13343), (0xc, -21866), (0x10, -13343), (0x14, -21866), (0x18, -21866), (0x1c, 507), (0x20, 22749), (0x21, -19429), (0x22, -19429), (0x23, 26968), (0x24, 19914), (0x28, 19914), (0x2c, 5903), (0x30, 19914), (0x34, 5903), (0x38, 5903), (0x3c, 14681)]),
    (511642574400, PairScoredRow.ofMoment 0xde [(0x0, 31704), (0x1, 20983), (0x2, 20983), (0x3, -42967), (0x4, -19774), (0x8, -19774), (0xc, 5817), (0x10, -19774), (0x14, 5817), (0x18, 5817), (0x1c, -42251), (0x20, 52094), (0x21, -3650), (0x22, -3650), (0x23, -2539), (0x24, 2565), (0x28, 2565), (0x2c, -5359), (0x30, 2565), (0x34, -5359), (0x38, -5359), (0x3c, -18857)]),
    (1764562224000000000000, PairScoredRow.ofCut 0xde 0xc 0x1111000f0111000c 0x0),
    (1511080089600, PairScoredRow.ofMoment 0xde [(0x0, -25), (0x1, -11380), (0x2, -11380), (0x3, 31322), (0x4, 26385), (0x8, 26385), (0xc, -7606), (0x10, 26385), (0x14, -7606), (0x18, -7606), (0x1c, 7529), (0x20, -62281), (0x21, -18756), (0x22, -18756), (0x23, -14556), (0x24, -18034), (0x28, -18034), (0x2c, -5768), (0x30, -18034), (0x34, -5768), (0x38, -5768), (0x3c, 23904)]),
    (623201277600, PairScoredRow.ofMoment 0xde [(0x0, 33371), (0x1, 15674), (0x2, 15674), (0x3, -9553), (0x4, -9995), (0x8, -9995), (0xc, 11220), (0x10, -9995), (0x14, 11220), (0x18, 11220), (0x1c, -68385), (0x20, 27656), (0x21, 4081), (0x22, 4081), (0x23, -21346), (0x24, -14738), (0x28, -14738), (0x2c, -5170), (0x30, -14738), (0x34, -5170), (0x38, -5170), (0x3c, -31053)]),
    (2082626169600, PairScoredRow.ofMoment 0xde [(0x0, -19219), (0x1, -9293), (0x2, -9293), (0x3, -21891), (0x4, -23700), (0x8, -23700), (0xc, 10838), (0x10, -23700), (0x14, 10838), (0x18, 10838), (0x1c, 25838), (0x20, 39786), (0x21, 17339), (0x22, 17339), (0x23, 40420), (0x24, 21353), (0x28, 21353), (0x2c, 17233), (0x30, 21353), (0x34, 17233), (0x38, 17233), (0x3c, 14030)]),
    (537679176000000000000, PairScoredRow.ofCut 0xde 0x3c 0x90001010e 0x0),
    (30510276000000000000, PairScoredRow.ofCut 0xde 0x3c 0x80000010f 0x0),
    (52167407328000, PairScoredRow.ofMoment 0xde [(0x0, -3829), (0x1, 3493), (0x2, 3493), (0x3, -2004), (0x4, -612), (0x8, -612), (0xc, -2050), (0x10, -612), (0x14, -2050), (0x18, -2050), (0x1c, -834), (0x20, 2409), (0x21, -586), (0x22, -586), (0x23, 1518), (0x24, -1833), (0x28, -1833), (0x2c, -1847), (0x30, -1833), (0x34, -1847), (0x38, -1847), (0x3c, 3658)])
  ]

private theorem rowsCorrect19 : rows19.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows19 := by
  simp only [rows19, Erdos23Certificate87To88Core.rows19, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup19 (B : AdjMatrix 8) : score19 B = Erdos23Certificate87To88Core.g19 B := by
  change (EvaluatedRootGroup.prunedPair 0xde rows19).evaluate B (degreePrunedRootSource B 6 0xde) = _
  exact core_pairScore 0xde rows19 B _ _ rowsCorrect19

private def rows20 : List (ℕ × PairScoredRow 25 6 87 88 0xec) :=
  [
    (828910872000000000000, PairScoredRow.ofCut 0xec 0x2b 0x11001100110015 0x0),
    (2140630941600000000000, PairScoredRow.ofCut 0xec 0x35 0x5040100050d 0x0),
    (1028175940800000000000, PairScoredRow.ofUpper 0xec)
  ]

private theorem rowsCorrect20 : rows20.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows20 := by
  rfl

theorem coreGroup20 (B : AdjMatrix 8) : score20 B = Erdos23Certificate87To88Core.g20 B := by
  change (EvaluatedRootGroup.prunedPair 0xec rows20).evaluate B (degreePrunedRootSource B 6 0xec) = _
  exact core_pairScore 0xec rows20 B _ _ rowsCorrect20

private def rows21 : List (ℕ × PairScoredRow 25 6 87 88 0x44b) :=
  [
    (256852077600000000000, PairScoredRow.ofCut 0x44b 0x21 0x4000000055555555 0x0),
    (20320622880, PairScoredRow.ofMoment 0x44b [(0x0, 8550), (0x1, -22921), (0x2, -6275), (0x4, -6275), (0x6, -1162), (0x8, -6275), (0xa, -1162), (0xc, -1162), (0xe, 23068), (0x10, -6275), (0x12, -1162), (0x14, -1162), (0x16, 23068), (0x18, -1162), (0x1a, 23068), (0x1c, 23068), (0x1e, 25230), (0x20, -6275), (0x22, -1162), (0x24, -1162), (0x26, 23068), (0x28, -1162), (0x2a, 23068), (0x2c, 23068), (0x2e, 25230), (0x30, -1162), (0x32, 23068), (0x34, 23068), (0x36, 25230), (0x38, 23068), (0x3a, 25230), (0x3c, 25230), (0x3e, 26216)]),
    (2115718042800000000000, PairScoredRow.ofUpper 0x44b),
    (709871627400000000000, PairScoredRow.ofCut 0x44b 0x1e 0x115155500000002 0x0)
  ]

private theorem rowsCorrect21 : rows21.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows21 := by
  simp only [rows21, Erdos23Certificate87To88Core.rows21, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup21 (B : AdjMatrix 8) : score21 B = Erdos23Certificate87To88Core.g21 B := by
  change (EvaluatedRootGroup.prunedPair 0x44b rows21).evaluate B (degreePrunedRootSource B 6 0x44b) = _
  exact core_pairScore 0x44b rows21 B _ _ rowsCorrect21

private def rows22 : List (ℕ × PairScoredRow 25 6 87 88 0x44c) :=
  [
    (1546862287200, PairScoredRow.ofMoment 0x44c [(0x0, -9037), (0x1, -8579), (0x2, 4300), (0x3, -40711), (0x4, 4300), (0x5, -40711), (0x8, 31322), (0xa, 13258), (0xc, 13258), (0x10, 31322), (0x12, 13258), (0x14, 13258), (0x18, -12504), (0x1a, -1996), (0x1c, -1996), (0x20, 31322), (0x22, 13258), (0x24, 13258), (0x28, -12504), (0x2a, -1996), (0x2c, -1996), (0x30, -12504), (0x32, -1996), (0x34, -1996), (0x38, -24906), (0x3a, 26286), (0x3c, 26286)]),
    (8084601498000000000000, PairScoredRow.ofCut 0x44c 0x5 0x1505050505050505 0x0),
    (1974081570000000000000, PairScoredRow.ofCut 0x44c 0xf 0x115001500150015 0x0),
    (25529251200, PairScoredRow.ofMoment 0x44c [(0x0, -17274), (0x1, -4), (0x2, 15039), (0x3, -32394), (0x4, 15039), (0x5, -32394), (0x8, 38727), (0xa, 5058), (0xc, 5058), (0x10, 38727), (0x12, 5058), (0x14, 5058), (0x18, 11997), (0x1a, -9022), (0x1c, -9022), (0x20, 38727), (0x22, 5058), (0x24, 5058), (0x28, 11997), (0x2a, -9022), (0x2c, -9022), (0x30, 11997), (0x32, -9022), (0x34, -9022), (0x38, -27291), (0x3a, 20405), (0x3c, 20405)]),
    (145266631200, PairScoredRow.ofMoment 0x44c [(0x2, -19462), (0x3, -19758), (0x4, 19462), (0x5, 19758), (0xa, 25244), (0xc, -25244), (0x12, 25244), (0x14, -25244), (0x1a, -25258), (0x1c, 25258), (0x22, 25244), (0x24, -25244), (0x2a, -25258), (0x2c, 25258), (0x32, -25258), (0x34, 25258), (0x3a, -20128), (0x3c, 20128)]),
    (594563246400, PairScoredRow.ofMoment 0x44c [(0x2, -4811), (0x3, 63824), (0x4, 4811), (0x5, -63824), (0xa, -2812), (0xc, 2812), (0x12, -2812), (0x14, 2812), (0x1a, 9274), (0x1c, -9274), (0x22, -2812), (0x24, 2812), (0x2a, 9274), (0x2c, -9274), (0x32, 9274), (0x34, -9274), (0x3a, 24932), (0x3c, -24932)]),
    (7037256024000000000000, PairScoredRow.ofUpper 0x44c),
    (129154248000000000000, PairScoredRow.ofCut 0x44c 0xf 0x515001500150005 0x0),
    (153221946556800, PairScoredRow.ofMoment 0x44c [(0x0, -4916), (0x1, -3861), (0x2, 87), (0x3, -1929), (0x4, 87), (0x5, -1929), (0x8, 2117), (0xa, 1299), (0xc, 1299), (0x10, 2117), (0x12, 1299), (0x14, 1299), (0x18, 2110), (0x1a, 354), (0x1c, 354), (0x20, 2117), (0x22, 1299), (0x24, 1299), (0x28, 2110), (0x2a, 354), (0x2c, 354), (0x30, 2110), (0x32, 354), (0x34, 354), (0x38, 821), (0x3a, 2750), (0x3c, 2750)]),
    (113824524643200, PairScoredRow.ofMoment 0x44c [(0x0, -650), (0x1, 5137), (0x2, -819), (0x3, 4155), (0x4, -819), (0x5, 4155), (0x8, -2108), (0xa, -512), (0xc, -512), (0x10, -2108), (0x12, -512), (0x14, -512), (0x18, -2019), (0x1a, -1111), (0x1c, -1111), (0x20, -2108), (0x22, -512), (0x24, -512), (0x28, -2019), (0x2a, -1111), (0x2c, -1111), (0x30, -2019), (0x32, -1111), (0x34, -1111), (0x38, 793), (0x3a, -1035), (0x3c, -1035)]),
    (5368172438400, PairScoredRow.ofMoment 0x44c [(0x0, -2466), (0x1, 1780), (0x2, -3795), (0x3, 1267), (0x4, -3795), (0x5, 1267), (0x8, -797), (0xa, 2149), (0xc, 2149), (0x10, -797), (0x12, 2149), (0x14, 2149), (0x18, -2713), (0x1a, -665), (0x1c, -665), (0x20, -797), (0x22, 2149), (0x24, 2149), (0x28, -2713), (0x2a, -665), (0x2c, -665), (0x30, -2713), (0x32, -665), (0x34, -665), (0x38, 1923), (0x3a, 589), (0x3c, 589)])
  ]

private theorem rowsCorrect22 : rows22.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows22 := by
  simp only [rows22, Erdos23Certificate87To88Core.rows22, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup22 (B : AdjMatrix 8) : score22 B = Erdos23Certificate87To88Core.g22 B := by
  change (EvaluatedRootGroup.prunedPair 0x44c rows22).evaluate B (degreePrunedRootSource B 6 0x44c) = _
  exact core_pairScore 0x44c rows22 B _ _ rowsCorrect22

private def rows23 : List (ℕ × PairScoredRow 25 6 87 88 0x44d) :=
  [
    (4868964396000000000000, PairScoredRow.ofCut 0x44d 0x3a 0x10101010101033 0x0),
    (3614577480000000000000, PairScoredRow.ofCut 0x44d 0x25 0x400000015151515 0x0),
    (4017821700000000000000, PairScoredRow.ofCut 0x44d 0x5 0x1515150515050504 0x0),
    (1100644236000000000000, PairScoredRow.ofCut 0x44d 0x3a 0x10101010101032 0x1),
    (2329966200000000000000, PairScoredRow.ofCut 0x44d 0xd 0x15001500150015 0x0),
    (185085792787200, PairScoredRow.ofMoment 0x44d [(0x0, -1792), (0x1, 6235), (0x2, -189), (0x4, -1566), (0x5, 3976), (0x8, -950), (0xa, -360), (0xc, -1282), (0x10, -950), (0x12, -360), (0x14, -1282), (0x18, -1887), (0x1a, -1821), (0x1c, -752), (0x20, -950), (0x22, -360), (0x24, -1282), (0x28, -1887), (0x2a, -1821), (0x2c, -752), (0x30, -1887), (0x32, -1821), (0x34, -752), (0x38, -2713), (0x3a, -729), (0x3c, -1170)]),
    (82654767139200, PairScoredRow.ofMoment 0x44d [(0x0, 671), (0x1, 5080), (0x2, -4439), (0x4, -150), (0x5, 4125), (0x8, 473), (0xa, -2375), (0xc, -624), (0x10, 473), (0x12, -2375), (0x14, -624), (0x18, -157), (0x1a, -2075), (0x1c, -1051), (0x20, 473), (0x22, -2375), (0x24, -624), (0x28, -157), (0x2a, -2075), (0x2c, -1051), (0x30, -157), (0x32, -2075), (0x34, -1051), (0x38, 1000), (0x3a, 867), (0x3c, -438)]),
    (176062719120000, PairScoredRow.ofMoment 0x44d [(0x0, -3535), (0x1, -4112), (0x2, 1976), (0x4, 86), (0x5, -1693), (0x8, -106), (0xa, 2702), (0xc, 998), (0x10, -106), (0x12, 2702), (0x14, 998), (0x18, -903), (0x1a, 904), (0x1c, 1261), (0x20, -106), (0x22, 2702), (0x24, 998), (0x28, -903), (0x2a, 904), (0x2c, 1261), (0x30, -903), (0x32, 904), (0x34, 1261), (0x38, -428), (0x3a, 3695), (0x3c, 3923)])
  ]

private theorem rowsCorrect23 : rows23.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows23 := by
  simp only [rows23, Erdos23Certificate87To88Core.rows23, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup23 (B : AdjMatrix 8) : score23 B = Erdos23Certificate87To88Core.g23 B := by
  change (EvaluatedRootGroup.prunedPair 0x44d rows23).evaluate B (degreePrunedRootSource B 6 0x44d) = _
  exact core_pairScore 0x44d rows23 B _ _ rowsCorrect23

private def rows24 : List (ℕ × PairScoredRow 25 6 87 88 0x454) :=
  [
    (267983550000, PairScoredRow.ofMoment 0x454 [(0x1, 63277), (0x2, -63277), (0x4, 352), (0x5, 18012), (0x8, 352), (0x9, 18012), (0xc, 7819), (0xd, 4216), (0x10, -352), (0x12, -18012), (0x1c, -11575), (0x20, -352), (0x22, -18012), (0x2c, -11575), (0x30, -7819), (0x32, -4216), (0x34, 11575), (0x38, 11575)]),
    (35728736400, PairScoredRow.ofMoment 0x454 [(0x4, -45100), (0x5, -74), (0x8, 45100), (0x9, 74), (0x10, -22302), (0x12, -36), (0x14, -40282), (0x18, 13625), (0x1c, -11390), (0x20, 22302), (0x22, 36), (0x24, -13625), (0x28, 40282), (0x2c, 11390), (0x34, -23033), (0x38, 23033)]),
    (504387756000000000000, PairScoredRow.ofCut 0x454 0x0 0x1115111411143228 0x0),
    (3924568238400, PairScoredRow.ofMoment 0x454 [(0x4, -17936), (0x5, -25411), (0x8, 17936), (0x9, 25411), (0x10, -13629), (0x12, -19308), (0x14, -55941), (0x18, 7633), (0x1c, -10240), (0x20, 13629), (0x22, 19308), (0x24, -7633), (0x28, 55941), (0x2c, 10240), (0x34, -13476), (0x38, 13476)]),
    (459905697000000000000, PairScoredRow.ofCut 0x454 0x3 0x1115111111113110 0x0),
    (645890155200, PairScoredRow.ofMoment 0x454 [(0x4, -40193), (0x5, -40188), (0x8, 40193), (0x9, 40188), (0x10, -13331), (0x12, -13330), (0x14, -30184), (0x18, 15148), (0x1c, 5207), (0x20, 13331), (0x22, 13330), (0x24, -15148), (0x28, 30184), (0x2c, -5207), (0x34, 15699), (0x38, -15699)]),
    (317800015200, PairScoredRow.ofMoment 0x454 [(0x0, 1217), (0x1, 7553), (0x2, 7553), (0x3, -45008), (0x4, 41407), (0x5, -6782), (0x8, 41407), (0x9, -6782), (0xc, 210), (0xd, -13036), (0x10, 41407), (0x12, -6782), (0x14, -4485), (0x18, -4485), (0x1c, -9904), (0x20, 41407), (0x22, -6782), (0x24, -4485), (0x28, -4485), (0x2c, -9904), (0x30, 210), (0x32, -13036), (0x34, -9904), (0x38, -9904), (0x3c, 1921)]),
    (75543584400, PairScoredRow.ofMoment 0x454 [(0x1, -55721), (0x2, 55721), (0x4, 642), (0x5, -16375), (0x8, 642), (0x9, -16375), (0xc, 30278), (0xd, -21003), (0x10, -642), (0x12, 16375), (0x1c, 341), (0x20, -642), (0x22, 16375), (0x2c, 341), (0x30, -30278), (0x32, 21003), (0x34, -341), (0x38, -341)]),
    (28891173600, PairScoredRow.ofMoment 0x454 [(0x1, -46889), (0x2, 46889), (0x4, 274), (0x5, 12241), (0x8, 274), (0x9, 12241), (0xc, 23022), (0xd, 39852), (0x10, -274), (0x12, -12241), (0x1c, 13846), (0x20, -274), (0x22, -12241), (0x2c, 13846), (0x30, -23022), (0x32, -39852), (0x34, -13846), (0x38, -13846)]),
    (435085070400, PairScoredRow.ofMoment 0x454 [(0x0, -43073), (0x1, -4233), (0x2, -4233), (0x3, 26015), (0x4, 14736), (0x5, 12469), (0x8, 14736), (0x9, 12469), (0xc, 13446), (0xd, -8011), (0x10, 14736), (0x12, 12469), (0x14, -26574), (0x18, -26574), (0x1c, -9048), (0x20, 14736), (0x22, 12469), (0x24, -26574), (0x28, -26574), (0x2c, -9048), (0x30, 13446), (0x32, -8011), (0x34, -9048), (0x38, -9048), (0x3c, 47952)]),
    (12767364856800, PairScoredRow.ofMoment 0x454 [(0x0, 9364), (0x1, 13362), (0x2, 13362), (0x3, 46735), (0x4, 1899), (0x5, 7308), (0x8, 1899), (0x9, 7308), (0xc, -9041), (0xd, -24507), (0x10, 1899), (0x12, 7308), (0x14, -10664), (0x18, -10664), (0x1c, -33267), (0x20, 1899), (0x22, 7308), (0x24, -10664), (0x28, -10664), (0x2c, -33267), (0x30, -9041), (0x32, -24507), (0x34, -33267), (0x38, -33267), (0x3c, -29947)]),
    (4697582895000000000000, PairScoredRow.ofCut 0x454 0x3f 0x100010115 0x0),
    (18098245562400, PairScoredRow.ofMoment 0x454 [(0x0, 567), (0x1, -921), (0x2, -921), (0x3, -4331), (0x4, 2406), (0x5, 1029), (0x8, 2406), (0x9, 1029), (0xc, 247), (0xd, -2424), (0x10, 2406), (0x12, 1029), (0x14, -1940), (0x18, -1940), (0x1c, 157), (0x20, 2406), (0x22, 1029), (0x24, -1940), (0x28, -1940), (0x2c, 157), (0x30, 247), (0x32, -2424), (0x34, 157), (0x38, 157), (0x3c, 4981)]),
    (95513361703200, PairScoredRow.ofMoment 0x454 [(0x0, 2348), (0x1, 2364), (0x2, 2364), (0x3, -5986), (0x4, 2396), (0x5, -714), (0x8, 2396), (0x9, -714), (0xc, 1576), (0xd, -2045), (0x10, 2396), (0x12, -714), (0x14, 1092), (0x18, 1092), (0x1c, -999), (0x20, 2396), (0x22, -714), (0x24, 1092), (0x28, 1092), (0x2c, -999), (0x30, 1576), (0x32, -2045), (0x34, -999), (0x38, -999), (0x3c, -614)])
  ]

private theorem rowsCorrect24 : rows24.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows24 := by
  simp only [rows24, Erdos23Certificate87To88Core.rows24, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup24 (B : AdjMatrix 8) : score24 B = Erdos23Certificate87To88Core.g24 B := by
  change (EvaluatedRootGroup.prunedPair 0x454 rows24).evaluate B (degreePrunedRootSource B 6 0x454) = _
  exact core_pairScore 0x454 rows24 B _ _ rowsCorrect24

private def rows25 : List (ℕ × PairScoredRow 25 6 87 88 0x455) :=
  [
    (2046587337000000000000, PairScoredRow.ofCut 0x455 0x3c 0x400040227 0x0),
    (8691961977000000000000, PairScoredRow.ofCut 0x455 0x3e 0x1000100010223 0x0),
    (2970768636000000000000, PairScoredRow.ofUpper 0x455),
    (129216379320000, PairScoredRow.ofMoment 0x455 [(0x0, 1844), (0x1, -3358), (0x2, -3358), (0x4, 2161), (0x5, -1838), (0x8, 2161), (0x9, -1838), (0xc, 1155), (0xd, -2179), (0x10, 2161), (0x12, -1838), (0x14, 1414), (0x18, 1414), (0x1c, 1167), (0x20, 2161), (0x22, -1838), (0x24, 1414), (0x28, 1414), (0x2c, 1167), (0x30, 1155), (0x32, -2179), (0x34, 1167), (0x38, 1167), (0x3c, 4030)]),
    (35762858816400, PairScoredRow.ofMoment 0x455 [(0x0, 3611), (0x1, 2033), (0x2, 2033), (0x4, 854), (0x5, -812), (0x8, 854), (0x9, -812), (0xc, -973), (0xd, 467), (0x10, 854), (0x12, -812), (0x14, -1177), (0x18, -1177), (0x1c, -2318), (0x20, 854), (0x22, -812), (0x24, -1177), (0x28, -1177), (0x2c, -2318), (0x30, -973), (0x32, 467), (0x34, -2318), (0x38, -2318), (0x3c, -6617)])
  ]

private theorem rowsCorrect25 : rows25.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows25 := by
  simp only [rows25, Erdos23Certificate87To88Core.rows25, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup25 (B : AdjMatrix 8) : score25 B = Erdos23Certificate87To88Core.g25 B := by
  change (EvaluatedRootGroup.prunedPair 0x455 rows25).evaluate B (degreePrunedRootSource B 6 0x455) = _
  exact core_pairScore 0x455 rows25 B _ _ rowsCorrect25

private def rows26 : List (ℕ × PairScoredRow 25 6 87 88 0x456) :=
  [
    (10171111464000000000000, PairScoredRow.ofCut 0x456 0x3c 0x40004020f 0x0),
    (2630039508000000000000, PairScoredRow.ofCut 0x456 0xd 0x111501050105000c 0x0),
    (6800195988000000000000, PairScoredRow.ofCut 0x456 0x9 0x1015001500150015 0x0),
    (8017856208000000000000, PairScoredRow.ofUpper 0x456),
    (7327482696000000000000, PairScoredRow.ofCut 0x456 0x3b 0x10001100110013 0x0),
    (146866568702400, PairScoredRow.ofMoment 0x456 [(0x0, 809), (0x1, -1384), (0x2, -1943), (0x3, -1635), (0x4, -222), (0x8, 773), (0x9, -2137), (0xc, -4037), (0x10, 3753), (0x12, 1050), (0x14, -1479), (0x18, 77), (0x1c, 269), (0x20, 3753), (0x22, 1050), (0x24, -1479), (0x28, 77), (0x2c, 269), (0x30, 993), (0x32, -949), (0x34, -2298), (0x38, 3239), (0x3c, 4111)]),
    (120554002598400, PairScoredRow.ofMoment 0x456 [(0x0, -278), (0x1, -870), (0x2, 804), (0x3, 116), (0x4, 1349), (0x8, -62), (0x9, 4910), (0xc, 3071), (0x10, -4337), (0x12, -517), (0x14, 1341), (0x18, -1573), (0x1c, 175), (0x20, -4337), (0x22, -517), (0x24, 1341), (0x28, -1573), (0x2c, 175), (0x30, -2337), (0x32, -3218), (0x34, 119), (0x38, 719), (0x3c, 189)]),
    (593891377776000, PairScoredRow.ofMoment 0x456 [(0x0, -2617), (0x1, 2091), (0x2, -1752), (0x3, 781), (0x4, 276), (0x8, -1462), (0x9, 4736), (0xc, 1494), (0x10, -3876), (0x12, -2309), (0x14, 1739), (0x18, 247), (0x1c, 1864), (0x20, -3876), (0x22, -2309), (0x24, 1739), (0x28, 247), (0x2c, 1864), (0x30, -210), (0x32, -684), (0x34, 1049), (0x38, 1280), (0x3c, 1070)]),
    (132604247433600, PairScoredRow.ofMoment 0x456 [(0x0, -763), (0x1, -6097), (0x2, 2311), (0x3, 628), (0x4, -508), (0x8, -1701), (0x9, 1915), (0xc, -113), (0x10, -2033), (0x12, 2658), (0x14, 972), (0x18, -1027), (0x1c, -255), (0x20, -2033), (0x22, 2658), (0x24, 972), (0x28, -1027), (0x2c, -255), (0x30, 1873), (0x32, 3451), (0x34, 1833), (0x38, 509), (0x3c, -2028)]),
    (257478600225600, PairScoredRow.ofMoment 0x456 [(0x0, 720), (0x1, -1024), (0x2, -170), (0x3, -1464), (0x4, 1381), (0x8, -293), (0x9, 5287), (0xc, 3943), (0x10, -4209), (0x12, -1518), (0x14, 979), (0x18, -171), (0x1c, 12), (0x20, -4209), (0x22, -1518), (0x24, 979), (0x28, -171), (0x2c, 12), (0x30, -106), (0x32, -1432), (0x34, 1717), (0x38, 561), (0x3c, -1852)])
  ]

private theorem rowsCorrect26 : rows26.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows26 := by
  simp only [rows26, Erdos23Certificate87To88Core.rows26, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup26 (B : AdjMatrix 8) : score26 B = Erdos23Certificate87To88Core.g26 B := by
  change (EvaluatedRootGroup.prunedPair 0x456 rows26).evaluate B (degreePrunedRootSource B 6 0x456) = _
  exact core_pairScore 0x456 rows26 B _ _ rowsCorrect26

private def rows27 : List (ℕ × PairScoredRow 25 6 87 88 0x45e) :=
  [
    (2193555852000000000000, PairScoredRow.ofCut 0x45e 0x23 0x1000000011151111 0x0),
    (6593566086000000000000, PairScoredRow.ofCut 0x45e 0x3c 0x40004010f 0x0),
    (16905885588000000000000, PairScoredRow.ofUpper 0x45e),
    (1380487104000000000000, PairScoredRow.ofCut 0x45e 0xd 0x115001500150005 0x0),
    (7172167500000000000000, PairScoredRow.ofCut 0x45e 0x13 0x111500001115 0x0),
    (73748833524000, PairScoredRow.ofMoment 0x45e [(0x0, -2343), (0x1, -4581), (0x2, 243), (0x3, -3273), (0x4, 146), (0x8, 146), (0xc, 203), (0x10, 460), (0x12, -241), (0x14, 3181), (0x18, 3181), (0x1c, 1328), (0x20, 460), (0x22, -241), (0x24, 3181), (0x28, 3181), (0x2c, 1328), (0x30, 257), (0x32, 4139), (0x34, 473), (0x38, 473), (0x3c, 698)]),
    (4176531018000000000000, PairScoredRow.ofCut 0x45e 0x3a 0x11001100110013 0x0),
    (55601563154400, PairScoredRow.ofMoment 0x45e [(0x0, 153), (0x1, 3522), (0x2, -248), (0x3, 4463), (0x4, 521), (0x8, 521), (0xc, 2067), (0x10, -2242), (0x12, 1044), (0x14, -2229), (0x18, -2229), (0x1c, -1861), (0x20, -2242), (0x22, 1044), (0x24, -2229), (0x28, -2229), (0x2c, -1861), (0x30, -1275), (0x32, -3547), (0x34, -1544), (0x38, -1544), (0x3c, -2186)]),
    (100525388515200, PairScoredRow.ofMoment 0x45e [(0x0, -2415), (0x1, -3693), (0x2, 4094), (0x3, 2978), (0x4, 805), (0x8, 805), (0xc, -46), (0x10, -2049), (0x12, 1710), (0x14, 217), (0x18, 217), (0x1c, 1507), (0x20, -2049), (0x22, 1710), (0x24, 217), (0x28, 217), (0x2c, 1507), (0x30, -3623), (0x32, 2133), (0x34, -2131), (0x38, -2131), (0x3c, 2804)]),
    (328352419742400, PairScoredRow.ofMoment 0x45e [(0x10, -2993), (0x12, -3601), (0x14, -3373), (0x18, -3373), (0x1c, -2307), (0x20, 2993), (0x22, 3601), (0x24, 3373), (0x28, 3373), (0x2c, 2307)])
  ]

private theorem rowsCorrect27 : rows27.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows27 := by
  simp only [rows27, Erdos23Certificate87To88Core.rows27, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup27 (B : AdjMatrix 8) : score27 B = Erdos23Certificate87To88Core.g27 B := by
  change (EvaluatedRootGroup.prunedPair 0x45e rows27).evaluate B (degreePrunedRootSource B 6 0x45e) = _
  exact core_pairScore 0x45e rows27 B _ _ rowsCorrect27

private def rows28 : List (ℕ × PairScoredRow 25 6 87 88 0x49e) :=
  [
    (8225499798000000000000, PairScoredRow.ofCut 0x49e 0x3 0x1111111111111110 0x0),
    (3479977908000000000000, PairScoredRow.ofCut 0x49e 0x33 0x100011101115 0x0),
    (4949422632000000000000, PairScoredRow.ofCut 0x49e 0x1d 0x111011500010005 0x0),
    (22814153100000000000000, PairScoredRow.ofUpper 0x49e),
    (8764989750000000000000, PairScoredRow.ofCut 0x49e 0xc 0x111111150002000a 0x0),
    (1345086000000000000, PairScoredRow.ofCut 0x49e 0x19 0x11101500100015 0x0),
    (1544522616000000000000, PairScoredRow.ofCut 0x49e 0x19 0x101010141010101c 0x0)
  ]

private theorem rowsCorrect28 : rows28.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows28 := by
  rfl

theorem coreGroup28 (B : AdjMatrix 8) : score28 B = Erdos23Certificate87To88Core.g28 B := by
  change (EvaluatedRootGroup.prunedPair 0x49e rows28).evaluate B (degreePrunedRootSource B 6 0x49e) = _
  exact core_pairScore 0x49e rows28 B _ _ rowsCorrect28

private def rows29 : List (ℕ × PairScoredRow 25 6 87 88 0x4a0) :=
  [
    (64762733400, PairScoredRow.ofMoment 0x4a0 [(0x1, -16932), (0x2, 959), (0x3, 18893), (0x4, -19370), (0x5, 42938), (0x6, 21776), (0x7, 17203), (0x8, 19370), (0x9, -2883), (0xa, -24045), (0xb, -1653), (0x10, -959), (0x11, 21162), (0x14, 24045), (0x15, 18137), (0x18, -21776), (0x19, -720), (0x20, 16932), (0x22, -21162), (0x24, 2883), (0x26, 720), (0x28, -42938), (0x2a, -18137), (0x30, -18893), (0x34, 1653), (0x38, -17203)]),
    (805765736400, PairScoredRow.ofMoment 0x4a0 [(0x7, 35355), (0xb, -35355), (0x15, -35355), (0x19, 35355), (0x26, -35355), (0x2a, 35355), (0x34, 35355), (0x38, -35355)]),
    (2553070698000000000000, PairScoredRow.ofCut 0x4a0 0x11 0x110055500000dd4 0x0),
    (2151803770200, PairScoredRow.ofMoment 0x4a0 [(0x1, -12331), (0x2, 21025), (0x3, 3880), (0x4, -32100), (0x5, -19830), (0x6, -4943), (0x7, -13246), (0x8, 32100), (0x9, 8823), (0xa, 23711), (0xb, 23086), (0x10, -21025), (0x11, -14887), (0x14, -23711), (0x15, -37043), (0x18, 4943), (0x19, -711), (0x20, 12331), (0x22, 14887), (0x24, -8823), (0x26, 711), (0x28, 19830), (0x2a, 37043), (0x30, -3880), (0x34, -23086), (0x38, 13246)]),
    (552855304800, PairScoredRow.ofMoment 0x4a0 [(0x0, 51199), (0x1, 16479), (0x2, 16479), (0x3, -5600), (0x4, 16479), (0x5, -5600), (0x6, -5600), (0x7, -25916), (0x8, 16479), (0x9, -5600), (0xa, -5600), (0xb, -25916), (0x10, 16479), (0x11, -5600), (0x14, -5600), (0x15, -25916), (0x18, -5600), (0x19, -25916), (0x20, 16479), (0x22, -5600), (0x24, -5600), (0x26, -25916), (0x28, -5600), (0x2a, -25916), (0x30, -5600), (0x34, -25916), (0x38, -25916)]),
    (598316871600, PairScoredRow.ofMoment 0x4a0 [(0x1, 2061), (0x2, 738), (0x3, 5307), (0x4, -10209), (0x5, -15449), (0x6, -17956), (0x7, -20457), (0x8, 10209), (0x9, 23263), (0xa, 20756), (0xb, 35912), (0x10, -738), (0x11, 2507), (0x14, -20756), (0x15, -24534), (0x18, 17956), (0x19, 31834), (0x20, -2061), (0x22, -2507), (0x24, -23263), (0x26, -31834), (0x28, 15449), (0x2a, 24534), (0x30, -5307), (0x34, -35912), (0x38, 20457)]),
    (3016699749000000000000, PairScoredRow.ofUpper 0x4a0),
    (1203229245000000000000, PairScoredRow.ofCut 0x4a0 0x3e 0x10002022b 0x0),
    (178459447500000000000, PairScoredRow.ofCut 0x4a0 0x20 0x110044003330ff8 0x0),
    (220250793000000000000, PairScoredRow.ofCut 0x4a0 0x1 0x111055503300dd0 0x0)
  ]

private theorem rowsCorrect29 : rows29.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows29 := by
  simp only [rows29, Erdos23Certificate87To88Core.rows29, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup29 (B : AdjMatrix 8) : score29 B = Erdos23Certificate87To88Core.g29 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a0 rows29).evaluate B (degreePrunedRootSource B 6 0x4a0) = _
  exact core_pairScore 0x4a0 rows29 B _ _ rowsCorrect29

private def rows30 : List (ℕ × PairScoredRow 25 6 87 88 0x4a1) :=
  [
    (102324006000000000000, PairScoredRow.ofCut 0x4a1 0x1 0x111055403330444 0x0),
    (8659637676000000000000, PairScoredRow.ofCut 0x4a1 0x2 0x111055103320330 0x0),
    (10092596130000000000000, PairScoredRow.ofCut 0x4a1 0x38 0x4400220676 0x0),
    (4352752800, PairScoredRow.ofMoment 0x4a1 [(0x1, -15897), (0x2, 15897), (0x5, 20774), (0x6, -20774), (0x9, 20774), (0xa, -20774), (0x10, -11419), (0x11, -41733), (0x14, -26765), (0x15, 17021), (0x18, -26765), (0x19, 17021), (0x20, 11419), (0x22, 41733), (0x24, 26765), (0x26, -17021), (0x28, 26765), (0x2a, -17021)]),
    (18975173688000000000000, PairScoredRow.ofUpper 0x4a1),
    (3794377140000000000000, PairScoredRow.ofCut 0x4a1 0x1d 0x1055500000007 0x0),
    (3133225134000000000000, PairScoredRow.ofCut 0x4a1 0xf 0x111011501130001 0x0),
    (3499848792000000000000, PairScoredRow.ofCut 0x4a1 0x2a 0x10001003330272 0x0),
    (51089517036000, PairScoredRow.ofMoment 0x4a1 [(0x0, 3558), (0x1, 326), (0x2, 326), (0x4, 1829), (0x5, 1146), (0x6, 1146), (0x8, 1829), (0x9, 1146), (0xa, 1146), (0x10, 977), (0x11, -1985), (0x14, -1569), (0x15, -1159), (0x18, -1569), (0x19, -1159), (0x20, 977), (0x22, -1985), (0x24, -1569), (0x26, -1159), (0x28, -1569), (0x2a, -1159), (0x30, -6486), (0x34, -2013), (0x38, -2013)]),
    (47271493569600, PairScoredRow.ofMoment 0x4a1 [(0x0, -509), (0x1, -703), (0x2, -703), (0x4, -2170), (0x5, -1894), (0x6, -1894), (0x8, -2170), (0x9, -1894), (0xa, -1894), (0x10, -1841), (0x11, -165), (0x14, 2761), (0x15, 620), (0x18, 2761), (0x19, 620), (0x20, -1841), (0x22, -165), (0x24, 2761), (0x26, 620), (0x28, 2761), (0x2a, 620), (0x30, 5288), (0x34, 2021), (0x38, 2021)]),
    (120060625550400, PairScoredRow.ofMoment 0x4a1 [(0x0, -3676), (0x1, -946), (0x2, -946), (0x4, -986), (0x5, -1330), (0x6, -1330), (0x8, -986), (0x9, -1330), (0xa, -1330), (0x10, 1127), (0x11, -1727), (0x14, -22), (0x15, 1893), (0x18, -22), (0x19, 1893), (0x20, 1127), (0x22, -1727), (0x24, -22), (0x26, 1893), (0x28, -22), (0x2a, 1893), (0x30, 5376), (0x34, 3459), (0x38, 3459)]),
    (76775062809600, PairScoredRow.ofMoment 0x4a1 [(0x1, -3240), (0x2, 3240), (0x5, 1629), (0x6, -1629), (0x9, 1629), (0xa, -1629), (0x10, -3173), (0x11, -1245), (0x14, -3253), (0x15, -843), (0x18, -3253), (0x19, -843), (0x20, 3173), (0x22, 1245), (0x24, 3253), (0x26, 843), (0x28, 3253), (0x2a, 843)]),
    (141715313733600, PairScoredRow.ofMoment 0x4a1 [(0x0, -2577), (0x1, -346), (0x2, -346), (0x4, -2491), (0x5, -1788), (0x6, -1788), (0x8, -2491), (0x9, -1788), (0xa, -1788), (0x10, 1945), (0x11, 586), (0x14, 227), (0x15, 914), (0x18, 227), (0x19, 914), (0x20, 1945), (0x22, 586), (0x24, 227), (0x26, 914), (0x28, 227), (0x2a, 914), (0x30, 6149), (0x34, 3026), (0x38, 3026)])
  ]

private theorem rowsCorrect30 : rows30.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows30 := by
  simp only [rows30, Erdos23Certificate87To88Core.rows30, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup30 (B : AdjMatrix 8) : score30 B = Erdos23Certificate87To88Core.g30 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a1 rows30).evaluate B (degreePrunedRootSource B 6 0x4a1) = _
  exact core_pairScore 0x4a1 rows30 B _ _ rowsCorrect30

private def rows31 : List (ℕ × PairScoredRow 25 6 87 88 0x4a3) :=
  [
    (40339584000000000000, PairScoredRow.ofCut 0x4a3 0x36 0x10003020703 0x0),
    (683889292800, PairScoredRow.ofMoment 0x4a3 [(0x0, -7800), (0x1, 25625), (0x2, -5754), (0x4, -5754), (0x6, -23691), (0x8, 3872), (0x9, 28037), (0xa, 6970), (0x10, 3872), (0x11, 28037), (0x14, 6970), (0x18, 14986), (0x19, 47429), (0x20, -22455), (0x22, -31183), (0x24, -31183), (0x26, -28097), (0x28, -8471), (0x2a, -21664), (0x30, -8471), (0x34, -21664), (0x38, 12690)]),
    (10143715896000000000000, PairScoredRow.ofUpper 0x4a3),
    (795212244000000000000, PairScoredRow.ofCut 0x4a3 0x36 0x10102000703 0x0),
    (4007186640000000000000, PairScoredRow.ofCut 0x4a3 0x6 0x111055502020202 0x0),
    (5337951048000000000000, PairScoredRow.ofCut 0x4a3 0x39 0x110555 0x0),
    (14840999870400, PairScoredRow.ofMoment 0x4a3 [(0x0, -2143), (0x1, 1607), (0x2, 2625), (0x4, 2625), (0x6, 944), (0x8, -2148), (0x9, 578), (0xa, 2789), (0x10, -2148), (0x11, 578), (0x14, 2789), (0x18, -3408), (0x19, -1399), (0x20, -1770), (0x22, 198), (0x24, 198), (0x26, 2651), (0x28, -3188), (0x2a, -876), (0x30, -3188), (0x34, -876), (0x38, -2650)]),
    (607298001897600, PairScoredRow.ofMoment 0x4a3 [(0x0, 687), (0x1, -2147), (0x2, 2709), (0x4, 2709), (0x6, 4807), (0x8, -717), (0x9, -3759), (0xa, 415), (0x10, -717), (0x11, -3759), (0x14, 415), (0x18, -1734), (0x19, -2066), (0x20, 312), (0x22, 1329), (0x24, 1329), (0x26, 1902), (0x28, -1379), (0x2a, 929), (0x30, -1379), (0x34, 929), (0x38, -2728)]),
    (118323074520000, PairScoredRow.ofMoment 0x4a3 [(0x0, -3513), (0x1, 850), (0x2, 1300), (0x4, 1300), (0x6, 132), (0x8, -1036), (0x9, 1828), (0xa, 4191), (0x10, -1036), (0x11, 1828), (0x14, 4191), (0x18, -1753), (0x19, 689), (0x20, -3772), (0x22, -1689), (0x24, -1689), (0x26, 897), (0x28, -2708), (0x2a, -479), (0x30, -2708), (0x34, -479), (0x38, -406)]),
    (177926208652800, PairScoredRow.ofMoment 0x4a3 [(0x0, -1006), (0x1, 4772), (0x2, 338), (0x4, 338), (0x6, -4117), (0x8, -1041), (0x9, 2763), (0xa, 1108), (0x10, -1041), (0x11, 2763), (0x14, 1108), (0x18, -3902), (0x19, 947), (0x20, 186), (0x22, -1074), (0x24, -1074), (0x26, -93), (0x28, -497), (0x2a, -3112), (0x30, -497), (0x34, -3112), (0x38, -900)]),
    (603103769035200, PairScoredRow.ofMoment 0x4a3 [(0x0, -1644), (0x1, -2984), (0x2, 1529), (0x4, 1529), (0x6, 5314), (0x8, -909), (0x9, -2405), (0xa, 145), (0x10, -909), (0x11, -2405), (0x14, 145), (0x18, 425), (0x19, -958), (0x20, 392), (0x22, 1225), (0x24, 1225), (0x26, 3301), (0x28, -1836), (0x2a, 3018), (0x30, -1836), (0x34, 3018), (0x38, -1451)]),
    (149592770323200, PairScoredRow.ofMoment 0x4a3 [(0x0, -1833), (0x1, 4789), (0x2, -399), (0x4, -399), (0x6, -1910), (0x8, -2055), (0x9, 2252), (0xa, 1257), (0x10, -2055), (0x11, 2252), (0x14, 1257), (0x18, -1474), (0x19, 3851), (0x20, -4129), (0x22, -1808), (0x24, -1808), (0x26, -1177), (0x28, -896), (0x2a, -798), (0x30, -896), (0x34, -798), (0x38, -1768)]),
    (317032610932800, PairScoredRow.ofMoment 0x4a3 [(0x0, 2169), (0x1, -97), (0x2, -2526), (0x4, -2526), (0x6, -2873), (0x8, 1941), (0x9, 2007), (0xa, -2215), (0x10, 1941), (0x11, 2007), (0x14, -2215), (0x18, 3550), (0x19, 1882), (0x20, 191), (0x22, -491), (0x24, -491), (0x26, -4364), (0x28, 1806), (0x2a, -554), (0x30, 1806), (0x34, -554), (0x38, 2456)])
  ]

private theorem rowsCorrect31 : rows31.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows31 := by
  simp only [rows31, Erdos23Certificate87To88Core.rows31, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup31 (B : AdjMatrix 8) : score31 B = Erdos23Certificate87To88Core.g31 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a3 rows31).evaluate B (degreePrunedRootSource B 6 0x4a3) = _
  exact core_pairScore 0x4a3 rows31 B _ _ rowsCorrect31

private def rows32 : List (ℕ × PairScoredRow 25 6 87 88 0x4ac) :=
  [
    (883039212000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x111051101310110 0x0),
    (353153304000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x110051001300530 0x0),
    (6725481984000000000000, PairScoredRow.ofUpper 0x4ac),
    (8804088216000000000000, PairScoredRow.ofCut 0x4ac 0x3a 0x1000300133 0x0),
    (4197863952000000000000, PairScoredRow.ofCut 0x4ac 0x24 0x10004000133050e 0x0),
    (78095716948800, PairScoredRow.ofMoment 0x4ac [(0x1, 204), (0x2, -204), (0x4, -3716), (0x5, -2546), (0x8, 3716), (0xa, 2546), (0x10, -2873), (0x11, 1775), (0x14, -3422), (0x15, 733), (0x18, -968), (0x20, 2873), (0x22, -1775), (0x24, 968), (0x28, 3422), (0x2a, -733), (0x34, -2254), (0x38, 2254)]),
    (43334322580800, PairScoredRow.ofMoment 0x4ac [(0x0, -2724), (0x1, 1042), (0x2, 1042), (0x3, -4221), (0x4, -2208), (0x5, 1710), (0x8, -2208), (0xa, 1710), (0x10, -1290), (0x11, 3856), (0x14, -282), (0x15, 1755), (0x18, 310), (0x20, -1290), (0x22, 3856), (0x24, 310), (0x28, -282), (0x2a, 1755), (0x30, -439), (0x34, 2935), (0x38, 2935)]),
    (514303704000000000000, PairScoredRow.ofCut 0x4ac 0x7 0x111050101030101 0x0),
    (82977713510400, PairScoredRow.ofMoment 0x4ac [(0x0, -612), (0x1, 4958), (0x2, 4958), (0x3, -135), (0x4, -526), (0x5, 2887), (0x8, -526), (0xa, 2887), (0x10, -1842), (0x11, 1438), (0x14, -1528), (0x15, -389), (0x18, -2263), (0x20, -1842), (0x22, 1438), (0x24, -2263), (0x28, -1528), (0x2a, -389), (0x30, -1434), (0x34, -1584), (0x38, -1584)]),
    (573473422411200, PairScoredRow.ofMoment 0x4ac [(0x1, 1775), (0x2, -1775), (0x4, 796), (0x5, 1855), (0x8, -796), (0xa, -1855), (0x10, 1839), (0x11, 3186), (0x14, 2614), (0x15, 4692), (0x18, -423), (0x20, -1839), (0x22, -3186), (0x24, 423), (0x28, -2614), (0x2a, -4692), (0x34, 459), (0x38, -459)]),
    (94529382465600, PairScoredRow.ofMoment 0x4ac [(0x0, 3758), (0x1, 89), (0x2, 89), (0x3, -4922), (0x4, 1429), (0x5, -443), (0x8, 1429), (0xa, -443), (0x10, 1650), (0x11, -2499), (0x14, -192), (0x15, -3016), (0x18, 1633), (0x20, 1650), (0x22, -2499), (0x24, 1633), (0x28, -192), (0x2a, -3016), (0x30, 3868), (0x34, 580), (0x38, 580)]),
    (160719874862400, PairScoredRow.ofMoment 0x4ac [(0x0, -2280), (0x1, 1248), (0x2, 1248), (0x3, -6851), (0x4, 162), (0x5, 3275), (0x8, 162), (0xa, 3275), (0x10, -778), (0x11, 1259), (0x14, 47), (0x15, 2106), (0x18, 734), (0x20, -778), (0x22, 1259), (0x24, 734), (0x28, 47), (0x2a, 2106), (0x30, -1514), (0x34, 1820), (0x38, 1820)]),
    (2606945616000000000000, PairScoredRow.ofCut 0x4ac 0x37 0x1010515 0x0),
    (251276056920000, PairScoredRow.ofMoment 0x4ac [(0x0, 3718), (0x1, -3341), (0x2, -3341), (0x3, 1117), (0x4, 2372), (0x5, -327), (0x8, 2372), (0xa, -327), (0x10, 1548), (0x11, -3468), (0x14, 869), (0x15, -2819), (0x18, 251), (0x20, 1548), (0x22, -3468), (0x24, 251), (0x28, 869), (0x2a, -2819), (0x30, 1992), (0x34, -629), (0x38, -629)])
  ]

private theorem rowsCorrect32 : rows32.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows32 := by
  simp only [rows32, Erdos23Certificate87To88Core.rows32, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup32 (B : AdjMatrix 8) : score32 B = Erdos23Certificate87To88Core.g32 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ac rows32).evaluate B (degreePrunedRootSource B 6 0x4ac) = _
  exact core_pairScore 0x4ac rows32 B _ _ rowsCorrect32

private def rows33 : List (ℕ × PairScoredRow 25 6 87 88 0x4ad) :=
  [
    (14577860124000000000000, PairScoredRow.ofCut 0x4ad 0x2a 0x11000001330032 0x0),
    (6782755356000000000000, PairScoredRow.ofCut 0x4ad 0x3c 0x400020427 0x0),
    (9082501524000000000000, PairScoredRow.ofCut 0x4ad 0x3a 0x11100000133 0x0),
    (22883668704000000000000, PairScoredRow.ofUpper 0x4ad),
    (7796898216000000000000, PairScoredRow.ofCut 0x4ad 0x19 0x10041400300434 0x0),
    (4516084008000000000000, PairScoredRow.ofCut 0x4ad 0x3a 0x1100000133 0x0),
    (123800706201600, PairScoredRow.ofMoment 0x4ad [(0x0, -1362), (0x1, 3243), (0x2, 3243), (0x4, -4506), (0x5, 1082), (0x8, -4506), (0xa, 1082), (0x10, -30), (0x11, 2218), (0x14, -2045), (0x15, 1199), (0x18, -2200), (0x20, -30), (0x22, 2218), (0x24, -2200), (0x28, -2045), (0x2a, 1199), (0x30, 1795), (0x34, -290), (0x38, -290)]),
    (885085403918400, PairScoredRow.ofMoment 0x4ad [(0x1, 2091), (0x2, -2091), (0x4, 906), (0x5, 2021), (0x8, -906), (0xa, -2021), (0x10, 2440), (0x11, 2919), (0x14, 1080), (0x15, 3734), (0x18, 3032), (0x20, -2440), (0x22, -2919), (0x24, -3032), (0x28, -1080), (0x2a, -3734), (0x34, -1395), (0x38, 1395)]),
    (674051822208000, PairScoredRow.ofMoment 0x4ad [(0x1, 2720), (0x2, -2720), (0x4, 3), (0x5, 2280), (0x8, -3), (0xa, -2280), (0x10, 1673), (0x11, 3715), (0x14, 1128), (0x15, 3938), (0x18, 1899), (0x20, -1673), (0x22, -3715), (0x24, -1899), (0x28, -1128), (0x2a, -3938), (0x34, -648), (0x38, 648)]),
    (35881742419200, PairScoredRow.ofMoment 0x4ad [(0x0, -1557), (0x1, 1264), (0x2, 1264), (0x4, -4571), (0x5, -1048), (0x8, -4571), (0xa, -1048), (0x10, 1050), (0x11, 1912), (0x14, -1034), (0x15, 1957), (0x18, -866), (0x20, 1050), (0x22, 1912), (0x24, -866), (0x28, -1034), (0x2a, 1957), (0x30, 4592), (0x34, 2062), (0x38, 2062)])
  ]

private theorem rowsCorrect33 : rows33.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows33 := by
  simp only [rows33, Erdos23Certificate87To88Core.rows33, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup33 (B : AdjMatrix 8) : score33 B = Erdos23Certificate87To88Core.g33 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ad rows33).evaluate B (degreePrunedRootSource B 6 0x4ad) = _
  exact core_pairScore 0x4ad rows33 B _ _ rowsCorrect33

private def rows34 : List (ℕ × PairScoredRow 25 6 87 88 0x4de) :=
  [
    (2811814560000000000000, PairScoredRow.ofCut 0x4de 0x23 0x1000000011111115 0x0),
    (88512819139200, PairScoredRow.ofMoment 0x4de [(0x0, 444), (0x1, -5694), (0x2, 300), (0x3, -4444), (0x4, -364), (0x8, -364), (0xc, -280), (0x10, -364), (0x14, -280), (0x18, -280), (0x1c, 453), (0x20, 2684), (0x22, 5196), (0x24, 1741), (0x28, 1741), (0x2c, 1035), (0x30, 1741), (0x34, 1035), (0x38, 1035), (0x3c, -429)]),
    (153816324000000000000, PairScoredRow.ofCut 0x4de 0x3c 0x50000000f 0x0),
    (119987215459200, PairScoredRow.ofMoment 0x4de [(0x0, -882), (0x1, 282), (0x2, 673), (0x3, 5811), (0x4, -2637), (0x8, -2637), (0xc, -1978), (0x10, -2637), (0x14, -1978), (0x18, -1978), (0x1c, -429), (0x20, -896), (0x22, 4510), (0x24, 1463), (0x28, 1463), (0x2c, -441), (0x30, 1463), (0x34, -441), (0x38, -441), (0x3c, -1995)]),
    (141602575593600, PairScoredRow.ofMoment 0x4de [(0x0, -3717), (0x1, -3252), (0x2, -1927), (0x3, -189), (0x4, -1197), (0x8, -1197), (0xc, -674), (0x10, -1197), (0x14, -674), (0x18, -674), (0x1c, 2082), (0x20, -1075), (0x22, 5389), (0x24, 2832), (0x28, 2832), (0x2c, 1592), (0x30, 2832), (0x34, 1592), (0x38, 1592), (0x3c, 121)]),
    (474060737956800, PairScoredRow.ofMoment 0x4de [(0x0, 1133), (0x1, 1374), (0x2, 3727), (0x3, 4780), (0x4, 907), (0x8, 907), (0xc, -1034), (0x10, 907), (0x14, -1034), (0x18, -1034), (0x1c, -1673), (0x20, -2242), (0x22, -2340), (0x24, -2843), (0x28, -2843), (0x2c, -2371), (0x30, -2843), (0x34, -2371), (0x38, -2371), (0x3c, -104)]),
    (2696473704000, PairScoredRow.ofMoment 0x4de [(0x0, 1831), (0x1, -3235), (0x2, 199), (0x3, -2518), (0x4, -1982), (0x8, -1982), (0xc, 210), (0x10, -1982), (0x14, 210), (0x18, 210), (0x1c, -2207), (0x20, 3793), (0x22, 5375), (0x24, 1183), (0x28, 1183), (0x2c, 2214), (0x30, 1183), (0x34, 2214), (0x38, 2214), (0x3c, -918)]),
    (101800417944000, PairScoredRow.ofMoment 0x4de [(0x0, 2033), (0x1, -4319), (0x2, 3325), (0x3, -4318), (0x4, 1418), (0x8, 1418), (0xc, 768), (0x10, 1418), (0x14, 768), (0x18, 768), (0x1c, -3832), (0x20, 3008), (0x22, 569), (0x24, -1408), (0x28, -1408), (0x2c, 1687), (0x30, -1408), (0x34, 1687), (0x38, 1687), (0x3c, -1088)]),
    (59681333049600, PairScoredRow.ofMoment 0x4de [(0x0, 1866), (0x1, 2734), (0x2, -4703), (0x3, -2762), (0x4, -619), (0x8, -619), (0xc, 3703), (0x10, -619), (0x14, 3703), (0x18, 3703), (0x1c, -1847), (0x20, -548), (0x22, -2484), (0x24, 426), (0x28, 426), (0x2c, -1138), (0x30, 426), (0x34, -1138), (0x38, -1138), (0x3c, 1646)]),
    (66310966276800, PairScoredRow.ofMoment 0x4de [(0x0, 1783), (0x1, -5074), (0x2, 4777), (0x3, 2131), (0x4, -496), (0x8, -496), (0xc, -2117), (0x10, -496), (0x14, -2117), (0x18, -2117), (0x1c, -151), (0x20, 2005), (0x22, 4077), (0x24, -887), (0x28, -887), (0x2c, 1368), (0x30, -887), (0x34, 1368), (0x38, 1368), (0x3c, 942)])
  ]

private theorem rowsCorrect34 : rows34.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows34 := by
  simp only [rows34, Erdos23Certificate87To88Core.rows34, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup34 (B : AdjMatrix 8) : score34 B = Erdos23Certificate87To88Core.g34 B := by
  change (EvaluatedRootGroup.prunedPair 0x4de rows34).evaluate B (degreePrunedRootSource B 6 0x4de) = _
  exact core_pairScore 0x4de rows34 B _ _ rowsCorrect34

private def rows35 : List (ℕ × PairScoredRow 25 6 87 88 0x4ec) :=
  [
    (7324025760000000000000, PairScoredRow.ofCut 0x4ec 0x18 0x11105150000002a 0x0),
    (1640134188000000000000, PairScoredRow.ofCut 0x4ec 0x3c 0x40001040f 0x0),
    (20442084192000000000000, PairScoredRow.ofUpper 0x4ec),
    (2187993564000000000000, PairScoredRow.ofCut 0x4ec 0x38 0x140010043e 0x0),
    (1045658160000000000000, PairScoredRow.ofCut 0x4ec 0x18 0x1004140010043c 0x0),
    (15839992656000000000000, PairScoredRow.ofCut 0x4ec 0x5 0x11105040111040c 0x0),
    (851012267904000, PairScoredRow.ofMoment 0x4ec [(0x0, 717), (0x1, 3873), (0x2, 267), (0x3, 3379), (0x4, 267), (0x5, 3379), (0x8, 224), (0xa, 136), (0x10, 224), (0x14, 136), (0x18, 171), (0x20, -3221), (0x22, -2725), (0x24, -2725), (0x28, -2351), (0x2a, -3238), (0x30, -2351), (0x34, -3238), (0x38, -2021)])
  ]

private theorem rowsCorrect35 : rows35.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows35 := by
  simp only [rows35, Erdos23Certificate87To88Core.rows35, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup35 (B : AdjMatrix 8) : score35 B = Erdos23Certificate87To88Core.g35 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ec rows35).evaluate B (degreePrunedRootSource B 6 0x4ec) = _
  exact core_pairScore 0x4ec rows35 B _ _ rowsCorrect35

private def rows36 : List (ℕ × PairScoredRow 25 6 87 88 0xcde) :=
  [
    (5309201188500000000000, PairScoredRow.ofCut 0xcde 0x34 0x10011001100110a 0x1),
    (412815774000000000000, PairScoredRow.ofCut 0xcde 0x2c 0x11100001111000b 0x0),
    (873574333500000000000, PairScoredRow.ofCut 0xcde 0x3 0x1111111111111010 0x0),
    (3012110536500000000000, PairScoredRow.ofCut 0xcde 0x3c 0x10001000f 0x0),
    (5498535039000000000000, PairScoredRow.ofUpper 0xcde)
  ]

private theorem rowsCorrect36 : rows36.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows36 := by
  rfl

theorem coreGroup36 (B : AdjMatrix 8) : score36 B = Erdos23Certificate87To88Core.g36 B := by
  change (EvaluatedRootGroup.prunedPair 0xcde rows36).evaluate B (degreePrunedRootSource B 6 0xcde) = _
  exact core_pairScore 0xcde rows36 B _ _ rowsCorrect36

private def rows37 : List (ℕ × PairScoredRow 25 6 87 88 0xce0) :=
  [
    (696161422800, PairScoredRow.ofMoment 0xce0 [(0x1, -23156), (0x2, 23156), (0x5, -46467), (0x6, 46467), (0x9, -46467), (0xa, 46467), (0x10, 4009), (0x14, 8044), (0x18, 8044), (0x20, -4009), (0x24, -8044), (0x28, -8044)]),
    (401020821000000000000, PairScoredRow.ofCut 0xce0 0x16 0x101011100000b2a 0x0),
    (6509175393600, PairScoredRow.ofMoment 0xce0 [(0x1, -41437), (0x2, 41437), (0x5, -33304), (0x6, 33304), (0x9, -33304), (0xa, 33304), (0x10, 21552), (0x14, 17322), (0x18, 17322), (0x20, -21552), (0x24, -17322), (0x28, -17322)]),
    (3790633797000, PairScoredRow.ofMoment 0xce0 [(0x1, -16443), (0x2, -16443), (0x3, -50165), (0x5, -12418), (0x6, -12418), (0x7, -25748), (0x9, -12418), (0xa, -12418), (0xb, -25748), (0x10, 16443), (0x14, 12418), (0x18, 12418), (0x20, 16443), (0x24, 12418), (0x28, 12418), (0x30, 50165), (0x34, 25748), (0x38, 25748)]),
    (1092712680000, PairScoredRow.ofMoment 0xce0 [(0x4, -14131), (0x5, -29654), (0x6, -29654), (0x7, -25327), (0x8, 14131), (0x9, 29654), (0xa, 29654), (0xb, 25327), (0x14, -29654), (0x18, 29654), (0x24, -29654), (0x28, 29654), (0x34, -25327), (0x38, 25327)]),
    (298567886400, PairScoredRow.ofMoment 0xce0 [(0x3, -60983), (0x7, 25309), (0xb, 25309), (0x30, 60983), (0x34, -25309), (0x38, -25309)]),
    (407669580000, PairScoredRow.ofMoment 0xce0 [(0x1, -19919), (0x2, -19919), (0x3, -35080), (0x5, -3439), (0x6, -3439), (0x7, -38266), (0x9, -3439), (0xa, -3439), (0xb, -38266), (0x10, 19919), (0x14, 3439), (0x18, 3439), (0x20, 19919), (0x24, 3439), (0x28, 3439), (0x30, 35080), (0x34, 38266), (0x38, 38266)]),
    (335186442000, PairScoredRow.ofMoment 0xce0 [(0x5, -28478), (0x6, -28478), (0x7, 29631), (0x9, 28478), (0xa, 28478), (0xb, -29631), (0x14, 28478), (0x18, -28478), (0x24, 28478), (0x28, -28478), (0x34, -29631), (0x38, 29631)]),
    (70417524600, PairScoredRow.ofMoment 0xce0 [(0x5, 19464), (0x6, 19464), (0x7, -41741), (0x9, -19464), (0xa, -19464), (0xb, 41741), (0x14, -19464), (0x18, 19464), (0x24, -19464), (0x28, 19464), (0x34, 41741), (0x38, -41741)]),
    (327018313800, PairScoredRow.ofMoment 0xce0 [(0x1, -11968), (0x2, -11968), (0x3, -18330), (0x5, 14241), (0x6, 14241), (0x7, 42227), (0x9, 14241), (0xa, 14241), (0xb, 42227), (0x10, 11968), (0x14, -14241), (0x18, -14241), (0x20, 11968), (0x24, -14241), (0x28, -14241), (0x30, 18330), (0x34, -42227), (0x38, -42227)]),
    (9336928986000, PairScoredRow.ofMoment 0xce0 [(0x4, -33361), (0x5, -30618), (0x6, -30618), (0x7, -8280), (0x8, 33361), (0x9, 30618), (0xa, 30618), (0xb, 8280), (0x14, -30618), (0x18, 30618), (0x24, -30618), (0x28, 30618), (0x34, -8280), (0x38, 8280)]),
    (1771962363000000000000, PairScoredRow.ofCut 0xce0 0x2 0x111011001100aba 0x0),
    (141721380000000000000, PairScoredRow.ofUpper 0xce0),
    (683038894500000000000, PairScoredRow.ofCut 0xce0 0x7 0x111010101010700 0x1),
    (727161939000000000000, PairScoredRow.ofCut 0xce0 0x10 0x110011100000ff8 0x0)
  ]

private theorem rowsCorrect37 : rows37.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows37 := by
  simp only [rows37, Erdos23Certificate87To88Core.rows37, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup37 (B : AdjMatrix 8) : score37 B = Erdos23Certificate87To88Core.g37 B := by
  change (EvaluatedRootGroup.prunedPair 0xce0 rows37).evaluate B (degreePrunedRootSource B 6 0xce0) = _
  exact core_pairScore 0xce0 rows37 B _ _ rowsCorrect37

private def rows38 : List (ℕ × PairScoredRow 25 6 87 88 0xce2) :=
  [
    (11320438716000000000000, PairScoredRow.ofCut 0xce2 0x39 0x1000100555 0x0),
    (8023875307200, PairScoredRow.ofMoment 0xce2 [(0x10, -45794), (0x14, -44042), (0x18, -31035), (0x20, 45794), (0x24, 44042), (0x28, 31035)]),
    (11136662280000000000000, PairScoredRow.ofCut 0xce2 0xb 0x111001100110050 0x0),
    (2945959272000000000000, PairScoredRow.ofCut 0xce2 0x6 0x111010101010b02 0x0),
    (10174607388000000000000, PairScoredRow.ofCut 0xce2 0x7 0x101010101010505 0x0),
    (6648883560000000000000, PairScoredRow.ofCut 0xce2 0x1 0x110011001100f50 0x0),
    (30385713672000000000000, PairScoredRow.ofUpper 0xce2),
    (4834512000000000000, PairScoredRow.ofCut 0xce2 0x2e 0x100000111020b 0x0),
    (263712217449600, PairScoredRow.ofMoment 0xce2 [(0x0, -2005), (0x1, 125), (0x2, 2781), (0x3, 6754), (0x4, -1346), (0x6, 567), (0x8, -1821), (0x9, 1977), (0xa, 1893), (0xb, 2235), (0x10, -286), (0x14, -1885), (0x18, 434), (0x20, -286), (0x24, -1885), (0x28, 434), (0x30, 341), (0x34, -879), (0x38, -4018)]),
    (27604581508800, PairScoredRow.ofMoment 0xce2 [(0x0, -3722), (0x1, -2244), (0x2, -698), (0x3, 803), (0x4, -4246), (0x6, -654), (0x8, -718), (0x9, -72), (0xa, 3968), (0xb, 3331), (0x10, 257), (0x14, -937), (0x18, 2654), (0x20, 257), (0x24, -937), (0x28, 2654), (0x30, 2871), (0x34, 1051), (0x38, 2974)]),
    (2165120604000000000000, PairScoredRow.ofCut 0xce2 0x38 0x1000100a5e 0x0),
    (212713311470400, PairScoredRow.ofMoment 0xce2 [(0x0, -3240), (0x1, -3827), (0x2, 552), (0x3, 1966), (0x4, 1253), (0x6, -126), (0x8, -1627), (0x9, -2338), (0xa, -1489), (0xb, -2156), (0x10, 1582), (0x14, 3243), (0x18, -179), (0x20, 1582), (0x24, 3243), (0x28, -179), (0x30, 2444), (0x34, 3794), (0x38, 2764)]),
    (650805288768000, PairScoredRow.ofMoment 0xce2 [(0x0, 1605), (0x1, 2620), (0x2, 3605), (0x3, 3989), (0x4, -1906), (0x6, -807), (0x8, -244), (0x9, 957), (0xa, 1294), (0xb, 3356), (0x10, -591), (0x14, -1357), (0x18, -2179), (0x20, -591), (0x24, -1357), (0x28, -2179), (0x30, -853), (0x34, -183), (0x38, -5368)]),
    (196759796745600, PairScoredRow.ofMoment 0xce2 [(0x0, 3901), (0x1, 773), (0x2, -943), (0x3, -2449), (0x4, 5231), (0x6, -1564), (0x8, 172), (0x9, 96), (0xa, -3336), (0xb, -5204), (0x10, 34), (0x14, 959), (0x18, -495), (0x20, 34), (0x24, 959), (0x28, -495), (0x30, 913), (0x34, 2171), (0x38, -1162)]),
    (277532857742400, PairScoredRow.ofMoment 0xce2 [(0x0, 4205), (0x1, 592), (0x2, 3068), (0x3, -1231), (0x4, 1336), (0x6, -2121), (0x8, -85), (0x9, -4444), (0xa, -1127), (0xb, -2981), (0x10, 1957), (0x14, 354), (0x18, -1356), (0x20, 1957), (0x24, 354), (0x28, -1356), (0x30, -2555), (0x34, 2666), (0x38, -3103)]),
    (24651755611200, PairScoredRow.ofMoment 0xce2 [(0x0, 1169), (0x1, -914), (0x2, -3387), (0x3, -3769), (0x4, 3266), (0x6, 3753), (0x8, 1045), (0x9, -1681), (0xa, -169), (0xb, -2208), (0x10, -2278), (0x14, 3335), (0x18, -1205), (0x20, -2278), (0x24, 3335), (0x28, -1205), (0x30, -369), (0x34, -1311), (0x38, 1079)])
  ]

private theorem rowsCorrect38 : rows38.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows38 := by
  simp only [rows38, Erdos23Certificate87To88Core.rows38, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup38 (B : AdjMatrix 8) : score38 B = Erdos23Certificate87To88Core.g38 B := by
  change (EvaluatedRootGroup.prunedPair 0xce2 rows38).evaluate B (degreePrunedRootSource B 6 0xce2) = _
  exact core_pairScore 0xce2 rows38 B _ _ rowsCorrect38

private def rows39 : List (ℕ × PairScoredRow 25 6 87 88 0xce6) :=
  [
    (21757760244000000000000, PairScoredRow.ofCut 0xce6 0xb 0x111001100110011 0x0),
    (17969842116000000000000, PairScoredRow.ofCut 0xce6 0x6 0x111010101010b02 0x0),
    (2528501760000000000000, PairScoredRow.ofCut 0xce6 0x38 0x100010081e 0x0),
    (2435567364000000000000, PairScoredRow.ofCut 0xce6 0x7 0x101010101010701 0x0),
    (5307624882000000000000, PairScoredRow.ofCut 0xce6 0x3 0x110011001100f10 0x0),
    (30453214896000000000000, PairScoredRow.ofUpper 0xce6),
    (1392482412000000000000, PairScoredRow.ofCut 0xce6 0x2b 0x11000001110013 0x0),
    (17877747722400, PairScoredRow.ofMoment 0xce6 [(0x0, -96), (0x1, 1446), (0x2, 1446), (0x3, 181), (0x4, -5536), (0x8, 1288), (0x9, 1680), (0xa, 1680), (0xb, -319), (0x10, -764), (0x14, -1523), (0x18, 1039), (0x20, -764), (0x24, -1523), (0x28, 1039), (0x30, 1810), (0x34, -4959), (0x38, 4679)]),
    (67564575057600, PairScoredRow.ofMoment 0xce6 [(0x0, -1722), (0x1, 2965), (0x2, 2965), (0x3, 6171), (0x4, -2706), (0x8, -2165), (0x9, 1604), (0xa, 1604), (0xb, 1556), (0x10, -1778), (0x14, -1712), (0x18, -2005), (0x20, -1778), (0x24, -1712), (0x28, -2005), (0x30, 507), (0x34, -1142), (0x38, -111)]),
    (152733583785600, PairScoredRow.ofMoment 0xce6 [(0x0, 3262), (0x1, -1141), (0x2, -1141), (0x3, -3213), (0x4, -5157), (0x8, 460), (0x9, 81), (0xa, 81), (0xb, 498), (0x10, 2848), (0x14, -2076), (0x18, 2530), (0x20, 2848), (0x24, -2076), (0x28, 2530), (0x30, 2638), (0x34, -86), (0x38, 2181)])
  ]

private theorem rowsCorrect39 : rows39.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows39 := by
  simp only [rows39, Erdos23Certificate87To88Core.rows39, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup39 (B : AdjMatrix 8) : score39 B = Erdos23Certificate87To88Core.g39 B := by
  change (EvaluatedRootGroup.prunedPair 0xce6 rows39).evaluate B (degreePrunedRootSource B 6 0xce6) = _
  exact core_pairScore 0xce6 rows39 B _ _ rowsCorrect39

private def rows40 : List (ℕ × PairScoredRow 25 6 87 88 0xcec) :=
  [
    (22730075478000000000000, PairScoredRow.ofCut 0xcec 0xa 0x11100110011002a 0x0),
    (1169097991200, PairScoredRow.ofMoment 0xcec [(0x0, 38098), (0x1, 24499), (0x2, 24499), (0x3, 4060), (0x4, -17577), (0x5, -14275), (0x8, -17577), (0xa, -14275), (0x10, 24085), (0x14, -24044), (0x18, -24044), (0x20, 24085), (0x24, -24044), (0x28, -24044), (0x30, 27909), (0x34, -32052), (0x38, -32052)]),
    (7317098892000000000000, PairScoredRow.ofUpper 0xcec),
    (37155564000000000000, PairScoredRow.ofCut 0xcec 0x7 0x111010101010500 0x0),
    (25808430859200, PairScoredRow.ofMoment 0xcec [(0x0, 6130), (0x1, 1642), (0x2, 1642), (0x3, -2051), (0x4, 417), (0x5, -2647), (0x8, 417), (0xa, -2647), (0x10, 1987), (0x14, -1779), (0x18, -1779), (0x20, 1987), (0x24, -1779), (0x28, -1779), (0x30, 525), (0x34, -2968), (0x38, -2968)]),
    (580656467786400, PairScoredRow.ofMoment 0xcec [(0x0, -4249), (0x1, -1469), (0x2, -1469), (0x3, 2997), (0x4, -315), (0x5, 1801), (0x8, -315), (0xa, 1801), (0x10, -3728), (0x14, 2407), (0x18, 2407), (0x20, -3728), (0x24, 2407), (0x28, 2407), (0x30, 342), (0x34, 2333), (0x38, 2333)]),
    (30238798716000, PairScoredRow.ofMoment 0xcec [(0x0, 3962), (0x1, 896), (0x2, 896), (0x3, -3727), (0x4, -466), (0x5, -3251), (0x8, -466), (0xa, -3251), (0x10, 4099), (0x14, -1130), (0x18, -1130), (0x20, 4099), (0x24, -1130), (0x28, -1130), (0x30, 2220), (0x34, -1342), (0x38, -1342)]),
    (141443156491200, PairScoredRow.ofMoment 0xcec [(0x1, 5019), (0x2, -5019), (0x4, -2397), (0x5, 2057), (0x8, 2397), (0xa, -2057), (0x14, -2639), (0x18, 2639), (0x24, -2639), (0x28, 2639), (0x34, -946), (0x38, 946)])
  ]

private theorem rowsCorrect40 : rows40.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows40 := by
  simp only [rows40, Erdos23Certificate87To88Core.rows40, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup40 (B : AdjMatrix 8) : score40 B = Erdos23Certificate87To88Core.g40 B := by
  change (EvaluatedRootGroup.prunedPair 0xcec rows40).evaluate B (degreePrunedRootSource B 6 0xcec) = _
  exact core_pairScore 0xcec rows40 B _ _ rowsCorrect40

private def rows41 : List (ℕ × PairScoredRow 25 6 87 88 0xd70) :=
  [
    (717216750000000000000, PairScoredRow.ofCut 0xd70 0x9 0x1010011000500d4 0x0),
    (712728688800, PairScoredRow.ofMoment 0xd70 [(0x1, 39274), (0x2, 9479), (0x3, 24237), (0x4, -48753), (0x5, -4712), (0x6, -19524), (0x8, -39274), (0x10, -9479), (0x18, -24237), (0x20, 48753), (0x28, 4712), (0x30, 19524)]),
    (5360558164800, PairScoredRow.ofMoment 0xd70 [(0x1, 16020), (0x2, 16020), (0x3, 27356), (0x4, 16020), (0x5, 27356), (0x6, 27356), (0x7, 44554), (0x8, -16020), (0x10, -16020), (0x18, -27356), (0x20, -16020), (0x28, -27356), (0x30, -27356), (0x38, -44554)])
  ]

private theorem rowsCorrect41 : rows41.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows41 := by
  simp only [rows41, Erdos23Certificate87To88Core.rows41, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup41 (B : AdjMatrix 8) : score41 B = Erdos23Certificate87To88Core.g41 B := by
  change (EvaluatedRootGroup.prunedPair 0xd70 rows41).evaluate B (degreePrunedRootSource B 6 0xd70) = _
  exact core_pairScore 0xd70 rows41 B _ _ rowsCorrect41

private def rows42 : List (ℕ × PairScoredRow 25 6 87 88 0xd78) :=
  [
    (4807200906000000000000, PairScoredRow.ofCut 0xd78 0x36 0x1010000010f 0x0),
    (3053254248000000000000, PairScoredRow.ofCut 0xd78 0x38 0x10000000fe 0x1),
    (2044764252000, PairScoredRow.ofMoment 0xd78 [(0x2, 32121), (0x3, 38318), (0x4, -32121), (0x5, -38318), (0x10, -32121), (0x18, -38318), (0x20, 32121), (0x28, 38318)]),
    (1305240264000000000000, PairScoredRow.ofUpper 0xd78),
    (1578617622000000000000, PairScoredRow.ofCut 0xd78 0x25 0x10000000105014c 0x1),
    (12606120000000000000, PairScoredRow.ofCut 0xd78 0x9 0x1010011000500d4 0x0),
    (201137932288800, PairScoredRow.ofMoment 0xd78 [(0x0, -4791), (0x1, 192), (0x2, -3101), (0x3, 2643), (0x4, -3101), (0x5, 2643), (0x6, 177), (0x7, -846), (0x8, 192), (0x10, -3101), (0x12, 2128), (0x18, 2643), (0x20, -3101), (0x24, 2128), (0x28, 2643), (0x30, 177), (0x38, -846)])
  ]

private theorem rowsCorrect42 : rows42.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows42 := by
  simp only [rows42, Erdos23Certificate87To88Core.rows42, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup42 (B : AdjMatrix 8) : score42 B = Erdos23Certificate87To88Core.g42 B := by
  change (EvaluatedRootGroup.prunedPair 0xd78 rows42).evaluate B (degreePrunedRootSource B 6 0xd78) = _
  exact core_pairScore 0xd78 rows42 B _ _ rowsCorrect42

private def rows43 : List (ℕ × PairScoredRow 25 6 87 88 0xdf8) :=
  [
    (5118325146000000000000, PairScoredRow.ofCut 0xdf8 0x13 0x11100000171 0x0),
    (906679868400, PairScoredRow.ofMoment 0xdf8 [(0x1, -39749), (0x2, -39749), (0x3, 31380), (0x4, -17545), (0x5, 11661), (0x6, 11661), (0x7, -16602), (0x8, 39749), (0x10, 39749), (0x18, -31380), (0x20, 17545), (0x28, -11661), (0x30, -11661), (0x38, 16602)]),
    (9569110752000000000000, PairScoredRow.ofCut 0xdf8 0x7 0x101010101010101 0x0),
    (1241555806800, PairScoredRow.ofMoment 0xdf8 [(0x1, 35950), (0x2, 35950), (0x3, -10461), (0x4, -32964), (0x5, -16246), (0x6, -16246), (0x7, -26291), (0x8, -35950), (0x10, -35950), (0x18, 10461), (0x20, 32964), (0x28, 16246), (0x30, 16246), (0x38, 26291)]),
    (2538062107200, PairScoredRow.ofMoment 0xdf8 [(0x1, -20188), (0x2, -20188), (0x3, -37711), (0x4, 15538), (0x5, -33607), (0x6, -33607), (0x7, -16203), (0x8, 20188), (0x10, 20188), (0x18, 37711), (0x20, -15538), (0x28, 33607), (0x30, 33607), (0x38, 16203)]),
    (14399126136000000000000, PairScoredRow.ofCut 0xdf8 0x9 0x1010011000100d4 0x0),
    (1652883537600, PairScoredRow.ofMoment 0xdf8 [(0x1, -4122), (0x2, 4122), (0x5, -4050), (0x6, 4050), (0x8, -50264), (0x10, 50264), (0x28, -49398), (0x30, 49398)]),
    (4429572885000000000000, PairScoredRow.ofCut 0xdf8 0x19 0x10111000000d5 0x0),
    (2907445766400, PairScoredRow.ofMoment 0xdf8 [(0x1, 5608), (0x2, 5608), (0x3, 30374), (0x4, 9979), (0x5, 39529), (0x6, 39529), (0x7, 28104), (0x8, -5608), (0x10, -5608), (0x18, -30374), (0x20, -9979), (0x28, -39529), (0x30, -39529), (0x38, -28104)]),
    (831009182400, PairScoredRow.ofMoment 0xdf8 [(0x1, 18397), (0x2, 18397), (0x3, 23226), (0x4, -850), (0x5, 39121), (0x6, 39121), (0x7, -26871), (0x8, -18397), (0x10, -18397), (0x18, -23226), (0x20, 850), (0x28, -39121), (0x30, -39121), (0x38, 26871)]),
    (19346709834000000000000, PairScoredRow.ofUpper 0xdf8),
    (3320143353000000000000, PairScoredRow.ofCut 0xdf8 0x19 0x1010111000000cc 0x0)
  ]

private theorem rowsCorrect43 : rows43.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows43 := by
  simp only [rows43, Erdos23Certificate87To88Core.rows43, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup43 (B : AdjMatrix 8) : score43 B = Erdos23Certificate87To88Core.g43 B := by
  change (EvaluatedRootGroup.prunedPair 0xdf8 rows43).evaluate B (degreePrunedRootSource B 6 0xdf8) = _
  exact core_pairScore 0xdf8 rows43 B _ _ rowsCorrect43

private def rows44 : List (ℕ × PairScoredRow 25 6 87 88 0x1df8) :=
  [
    (842037193000000000000, PairScoredRow.ofCut 0x1df8 0x38 0xfe 0x1),
    (3327866226000000000000, PairScoredRow.ofCut 0x1df8 0x15 0x10001010000014c 0x1),
    (1222550590800, PairScoredRow.ofMoment 0x1df8 [(0x1, -38103), (0x2, -38103), (0x3, 14554), (0x4, -38103), (0x5, 14554), (0x6, 14554), (0x7, 2988), (0x8, 38103), (0x10, 38103), (0x18, -14554), (0x20, 38103), (0x28, -14554), (0x30, -14554), (0x38, -2988)]),
    (3945036880000000000000, PairScoredRow.ofUpper 0x1df8)
  ]

private theorem rowsCorrect44 : rows44.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate87To88Core.rows44 := by
  simp only [rows44, Erdos23Certificate87To88Core.rows44, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem coreGroup44 (B : AdjMatrix 8) : score44 B = Erdos23Certificate87To88Core.g44 B := by
  change (EvaluatedRootGroup.prunedPair 0x1df8 rows44).evaluate B (degreePrunedRootSource B 6 0x1df8) = _
  exact core_pairScore 0x1df8 rows44 B _ _ rowsCorrect44

private theorem coreBlock0 (B : AdjMatrix 8) :
    score7 B + (score8 B + (score9 B + (score10 B + 0))) = Erdos23Certificate87To88Core.block0 B := by
  rw [coreGroup7, coreGroup8, coreGroup9, coreGroup10]
  rfl

private theorem coreBlock1 (B : AdjMatrix 8) :
    score11 B + (score12 B + (score13 B + (score14 B + 0))) = Erdos23Certificate87To88Core.block1 B := by
  rw [coreGroup11, coreGroup12, coreGroup13, coreGroup14]
  rfl

private theorem coreBlock2 (B : AdjMatrix 8) :
    score15 B + (score16 B + (score17 B + (score18 B + 0))) = Erdos23Certificate87To88Core.block2 B := by
  rw [coreGroup15, coreGroup16, coreGroup17, coreGroup18]
  rfl

private theorem coreBlock3 (B : AdjMatrix 8) :
    score19 B + (score20 B + (score21 B + (score22 B + 0))) = Erdos23Certificate87To88Core.block3 B := by
  rw [coreGroup19, coreGroup20, coreGroup21, coreGroup22]
  rfl

private theorem coreBlock4 (B : AdjMatrix 8) :
    score23 B + (score24 B + (score25 B + (score26 B + 0))) = Erdos23Certificate87To88Core.block4 B := by
  rw [coreGroup23, coreGroup24, coreGroup25, coreGroup26]
  rfl

private theorem coreBlock5 (B : AdjMatrix 8) :
    score27 B + (score28 B + (score29 B + (score30 B + 0))) = Erdos23Certificate87To88Core.block5 B := by
  rw [coreGroup27, coreGroup28, coreGroup29, coreGroup30]
  rfl

private theorem coreBlock6 (B : AdjMatrix 8) :
    score31 B + (score32 B + (score33 B + (score34 B + 0))) = Erdos23Certificate87To88Core.block6 B := by
  rw [coreGroup31, coreGroup32, coreGroup33, coreGroup34]
  rfl

private theorem coreBlock7 (B : AdjMatrix 8) :
    score35 B + (score36 B + (score37 B + (score38 B + 0))) = Erdos23Certificate87To88Core.block7 B := by
  rw [coreGroup35, coreGroup36, coreGroup37, coreGroup38]
  rfl

private theorem coreBlock8 (B : AdjMatrix 8) :
    score39 B + (score40 B + (score41 B + (score42 B + 0))) = Erdos23Certificate87To88Core.block8 B := by
  rw [coreGroup39, coreGroup40, coreGroup41, coreGroup42]
  rfl

private theorem coreBlock9 (B : AdjMatrix 8) :
    score43 B + (score44 B + 0) = Erdos23Certificate87To88Core.block9 B := by
  rw [coreGroup43, coreGroup44]
  rfl

private theorem largeScore_unfold (w : ℕ) :
    largeScore w = score7 (matrix 8 w) + (score8 (matrix 8 w) + (score9 (matrix 8 w) + (score10 (matrix 8 w) + (score11 (matrix 8 w) + (score12 (matrix 8 w) + (score13 (matrix 8 w) + (score14 (matrix 8 w) + (score15 (matrix 8 w) + (score16 (matrix 8 w) + (score17 (matrix 8 w) + (score18 (matrix 8 w) + (score19 (matrix 8 w) + (score20 (matrix 8 w) + (score21 (matrix 8 w) + (score22 (matrix 8 w) + (score23 (matrix 8 w) + (score24 (matrix 8 w) + (score25 (matrix 8 w) + (score26 (matrix 8 w) + (score27 (matrix 8 w) + (score28 (matrix 8 w) + (score29 (matrix 8 w) + (score30 (matrix 8 w) + (score31 (matrix 8 w) + (score32 (matrix 8 w) + (score33 (matrix 8 w) + (score34 (matrix 8 w) + (score35 (matrix 8 w) + (score36 (matrix 8 w) + (score37 (matrix 8 w) + (score38 (matrix 8 w) + (score39 (matrix 8 w) + (score40 (matrix 8 w) + (score41 (matrix 8 w) + (score42 (matrix 8 w) + (score43 (matrix 8 w) + (score44 (matrix 8 w) + 0))))))))))))))))))))))))))))))))))))) := rfl

theorem largeScore_eq_core (w : ℕ) : largeScore w = Erdos23Certificate87To88Core.score (matrix 8 w) := by
  rw [largeScore_unfold]
  unfold Erdos23Certificate87To88Core.score
  simp only [← coreBlock0, ← coreBlock1, ← coreBlock2, ← coreBlock3, ← coreBlock4, ← coreBlock5, ← coreBlock6, ← coreBlock7, ← coreBlock8, ← coreBlock9, add_zero, add_assoc]

end Erdos23Certificate87To88


