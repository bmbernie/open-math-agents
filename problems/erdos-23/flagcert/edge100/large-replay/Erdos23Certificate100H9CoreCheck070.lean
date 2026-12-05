import Erdos23Certificate100H9CorePart070
import FlagReplayCorePair
import FlagReplayCoreTagModels
import Erdos23Certificate100H9LargePart070

namespace Erdos23Certificate100H9
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def rows70 : List (Nat × PairScoredRow 25 7 100 100 0x8ce0) := [
    (28048928356965886634880000000000000, PairScoredRow.ofUpper 0x8ce0),
    (61310553299104324146624000, PairScoredRow.ofMoment 0x8ce0 [(0x0, 41313), (0x1, 13790), (0x2, -4394), (0x3, -601), (0x4, 9220), (0x5, -6769), (0x6, 2913), (0x7, 3896), (0x8, 9220), (0x9, -6769), (0xa, 2913), (0xb, 3896), (0x10, 2559), (0x14, 720), (0x18, 720), (0x20, 2559), (0x24, 720), (0x28, 720), (0x30, 47940), (0x34, -9831), (0x38, -9831), (0x40, -8171), (0x42, -61151), (0x44, -375), (0x46, -4810), (0x48, -375), (0x4a, -4810), (0x50, 2127), (0x54, -57), (0x58, -57), (0x60, 2127), (0x64, -57), (0x68, -57), (0x70, 32624), (0x74, -13067), (0x78, -13067)]),
    (242471052439697355696576000, PairScoredRow.ofMoment 0x8ce0 [(0x5, 44695), (0x6, -3183), (0x7, -5618), (0x9, -44695), (0xa, 3183), (0xb, 5618), (0x14, -12731), (0x18, 12731), (0x24, -12731), (0x28, 12731), (0x34, -47084), (0x38, 47084), (0x44, -6096), (0x46, 11075), (0x48, 6096), (0x4a, -11075), (0x54, -8603), (0x58, 8603), (0x64, -8603), (0x68, 8603), (0x74, -10571), (0x78, 10571)]),
    (185247099644578045683840000000000000, PairScoredRow.ofCut 0x8ce0 0x39 0x1100110011055500000010001000f4 0x0),
    (14304389432352510062880000, PairScoredRow.ofMoment 0x8ce0 [(0x4, -1510), (0x5, 12554), (0x6, 26651), (0x7, -7209), (0x8, 1510), (0x9, -12554), (0xa, -26651), (0xb, 7209), (0x14, -1368), (0x18, 1368), (0x24, -1368), (0x28, 1368), (0x34, -53397), (0x38, 53397), (0x44, -5473), (0x46, -19574), (0x48, 5473), (0x4a, 19574), (0x54, -2587), (0x58, 2587), (0x64, -2587), (0x68, 2587), (0x74, 28220), (0x78, -28220)]),
    (86891403241411125477120000000000000, PairScoredRow.ofCut 0x8ce0 0x4b 0x110001000100100111001000110173 0x0),
    (1324726800295546327680000, PairScoredRow.ofMoment 0x8ce0 [(0x4, 1432), (0x5, -38053), (0x6, 4698), (0x7, 13145), (0x8, -1432), (0x9, 38053), (0xa, -4698), (0xb, -13145), (0x14, -1200), (0x18, 1200), (0x24, -1200), (0x28, 1200), (0x34, -53323), (0x38, 53323), (0x44, 4262), (0x46, -5625), (0x48, -4262), (0x4a, 5625), (0x54, 1699), (0x58, -1699), (0x64, 1699), (0x68, -1699), (0x74, -21289), (0x78, 21289)]),
    (5634232927465428072864000, PairScoredRow.ofMoment 0x8ce0 [(0x4, -93), (0x5, 5984), (0x6, -2814), (0x7, 34544), (0x8, 93), (0x9, -5984), (0xa, 2814), (0xb, -34544), (0x34, -15075), (0x38, 15075), (0x44, -16809), (0x46, 34083), (0x48, 16809), (0x4a, -34083), (0x54, 1615), (0x58, -1615), (0x64, 1615), (0x68, -1615), (0x74, -45676), (0x78, 45676)]),
    (385400280149355114262080000000000000, PairScoredRow.ofCut 0x8ce0 0xb 0x1110111011100550011001100110051 0x0),
    (25908079363643969331840000, PairScoredRow.ofMoment 0x8ce0 [(0x4, 5096), (0x5, 43721), (0x6, 11613), (0x7, 45820), (0x8, -5096), (0x9, -43721), (0xa, -11613), (0xb, -45820), (0x14, 443), (0x18, -443), (0x24, 443), (0x28, -443), (0x34, -15643), (0x38, 15643), (0x44, -1430), (0x46, -8366), (0x48, 1430), (0x4a, 8366), (0x54, 948), (0x58, -948), (0x64, 948), (0x68, -948), (0x74, 22566), (0x78, -22566)]),
    (289430576552203126286400000000000000, PairScoredRow.ofCut 0x8ce0 0xb 0x11100110011005500110010001000b0 0x0),
    (232935523461758041958880000, PairScoredRow.ofMoment 0x8ce0 [(0x0, 34513), (0x1, 5241), (0x2, -3806), (0x3, -4072), (0x4, 13070), (0x5, 42461), (0x6, -7266), (0x7, 4487), (0x8, 13070), (0x9, 42461), (0xa, -7266), (0xb, 4487), (0x10, -1479), (0x14, -797), (0x18, -797), (0x20, -1479), (0x24, -797), (0x28, -797), (0x30, -370), (0x34, -28064), (0x38, -28064), (0x40, 29), (0x42, 20553), (0x44, 1542), (0x46, -12104), (0x48, 1542), (0x4a, -12104), (0x50, 1786), (0x54, 5590), (0x58, 5590), (0x60, 1786), (0x64, 5590), (0x68, 5590), (0x70, -3853), (0x74, -33229), (0x78, -33229)]),
    (12233593933142043325248000, PairScoredRow.ofMoment 0x8ce0 [(0x0, -33199), (0x1, -8922), (0x2, -7227), (0x3, -1206), (0x4, -24532), (0x5, 22894), (0x6, -5571), (0x7, 29567), (0x8, -24532), (0x9, 22894), (0xa, -5571), (0xb, 29567), (0x10, 2370), (0x14, 495), (0x18, 495), (0x20, 2370), (0x24, 495), (0x28, 495), (0x30, 23043), (0x34, 17221), (0x38, 17221), (0x40, 2551), (0x42, -11817), (0x44, -2295), (0x46, -39999), (0x48, -2295), (0x4a, -39999), (0x50, -2453), (0x54, 1103), (0x58, 1103), (0x60, -2453), (0x64, 1103), (0x68, 1103), (0x70, -12438), (0x74, 4328), (0x78, 4328)]),
    (51967279500150704770080000, PairScoredRow.ofMoment 0x8ce0 [(0x0, 7590), (0x1, 54312), (0x2, 3783), (0x3, -14944), (0x4, 14448), (0x5, 28809), (0x6, -9696), (0x7, -4138), (0x8, 14448), (0x9, 28809), (0xa, -9696), (0xb, -4138), (0x10, 1172), (0x14, 408), (0x18, 408), (0x20, 1172), (0x24, 408), (0x28, 408), (0x30, 26972), (0x34, 9240), (0x38, 9240), (0x40, 2533), (0x42, -10315), (0x44, 2692), (0x46, -32409), (0x48, 2692), (0x4a, -32409), (0x54, -8219), (0x58, -8219), (0x64, -8219), (0x68, -8219), (0x70, -24932), (0x74, -14728), (0x78, -14728)]),
    (121682009208953614861440000000000000, PairScoredRow.ofCut 0x8ce0 0x7 0x1110111011105100111011101110700 0x0),
    (13942259834456908763424000, PairScoredRow.ofMoment 0x8ce0 [(0x4, -21508), (0x5, -44886), (0x6, 8845), (0x7, 19967), (0x8, 21508), (0x9, 44886), (0xa, -8845), (0xb, -19967), (0x14, -11789), (0x18, 11789), (0x24, -11789), (0x28, 11789), (0x34, 12055), (0x38, -12055), (0x44, -6261), (0x46, -6371), (0x48, 6261), (0x4a, 6371), (0x54, 5835), (0x58, -5835), (0x64, 5835), (0x68, -5835), (0x74, -38400), (0x78, 38400)])
  ]

private theorem checkedRows70 : rows70.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows70 := by
  simp only [rows70, Erdos23Certificate100H9Core.rows70, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup70 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged70 B tags = Erdos23Certificate100H9LargeGroup070.group.evaluate B (degreePrunedRootSource B 7 0x8ce0) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8ce0 rows70).evaluate B (degreePrunedRootSource B 7 0x8ce0)
  rw [core_pairScore 0x8ce0 rows70 B _ _ checkedRows70]
  unfold Erdos23Certificate100H9Core.tagged70
  apply core_taggedPairScore_eq B tags valid 0x8ce0 Erdos23Certificate100H9Core.autos70 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8ce0 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK70, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows71 : List (Nat × PairScoredRow 25 7 100 100 0x8ce2) := [
    (191447666448897457589760000000000000, PairScoredRow.ofUpper 0x8ce2),
    (123244005308398537368960000000000000, PairScoredRow.ofCut 0x8ce2 0x46 0x1010100010000000111010101010f02 0x0),
    (30399599252918230030080000000000000, PairScoredRow.ofCut 0x8ce2 0x1 0x1100110011005440110011001100c40 0x0),
    (12715202478496684408704000, PairScoredRow.ofMoment 0x8ce2 [(0x0, 16058), (0x1, 44763), (0x2, -17149), (0x3, 43776), (0x4, 3631), (0x6, -1028), (0x8, -1322), (0x9, 3095), (0xa, 2772), (0xb, -1653), (0x10, 1166), (0x14, -7138), (0x18, 2212), (0x20, 1166), (0x24, -7138), (0x28, 2212), (0x30, -6330), (0x34, -20748), (0x38, 15118), (0x40, -9067), (0x42, 10643), (0x44, -7642), (0x46, -32634), (0x48, -6657), (0x4a, -24320), (0x50, -9190), (0x54, 1445), (0x58, 1761), (0x60, -9190), (0x64, 1445), (0x68, 1761), (0x70, -6271), (0x74, -49078), (0x78, 9826)]),
    (27642818837618766270720000000000000, PairScoredRow.ofCut 0x8ce2 0x7 0x1110111011105140101010101010700 0x0),
    (316752534368551394023680000000000000, PairScoredRow.ofCut 0x8ce2 0x46 0x1010101010101000111010101010a02 0x0),
    (493199441929162779592320000000000000, PairScoredRow.ofCut 0x8ce2 0x1 0x1110111011105440110010001000d44 0x0),
    (114248167117062588086400000000000000, PairScoredRow.ofCut 0x8ce2 0xb 0x1110011001100550011001100110050 0x0),
    (255702499270872849740160000000000000, PairScoredRow.ofCut 0x8ce2 0x7 0x1110111011105000111010101010600 0x0),
    (183864517822521993840768000, PairScoredRow.ofMoment 0x8ce2 [(0x0, 48792), (0x1, 22665), (0x2, 2307), (0x3, -5307), (0x4, 5229), (0x6, 1541), (0x8, 7668), (0x9, -12400), (0xa, 10236), (0xb, -19537), (0x10, 24924), (0x14, -7117), (0x18, -17486), (0x20, 24924), (0x24, -7117), (0x28, -17486), (0x30, 27533), (0x34, 7251), (0x38, -3985), (0x40, 668), (0x42, 18108), (0x44, -9964), (0x46, -23562), (0x48, 4359), (0x4a, -7567), (0x50, 5975), (0x54, 16951), (0x58, 10426), (0x60, 5975), (0x64, 16951), (0x68, 10426), (0x70, -14078), (0x74, 328), (0x78, -37959)]),
    (213124130554693720025664000, PairScoredRow.ofMoment 0x8ce2 [(0x0, -13381), (0x1, 31337), (0x2, -7312), (0x3, 6235), (0x4, 6711), (0x6, -24792), (0x8, -3761), (0x9, 49577), (0xa, -17727), (0xb, 26023), (0x10, -25165), (0x14, -3509), (0x18, -4651), (0x20, -25165), (0x24, -3509), (0x28, -4651), (0x30, -1116), (0x34, -10814), (0x38, -23811), (0x40, -10969), (0x42, 4177), (0x44, 11100), (0x46, 2472), (0x48, -9933), (0x4a, -28888), (0x50, -1645), (0x54, -1541), (0x58, 20178), (0x60, -1645), (0x64, -1541), (0x68, 20178), (0x70, -9433), (0x74, -21737), (0x78, 4203)]),
    (114177708189682712910720000000000000, PairScoredRow.ofCut 0x8ce2 0x78 0x50001000100010085e 0x0),
    (209971464152549939642880000000000000, PairScoredRow.ofCut 0x8ce2 0x7e 0x100010101000100010001021f 0x0),
    (121770574751359758026880000, PairScoredRow.ofMoment 0x8ce2 [(0x0, 31004), (0x1, 35427), (0x2, 20877), (0x3, -20045), (0x4, 15581), (0x6, 16821), (0x8, -18313), (0x9, 5749), (0xa, -10508), (0xb, 24584), (0x10, 746), (0x14, -12919), (0x18, -3603), (0x20, 746), (0x24, -12919), (0x28, -3603), (0x30, 15073), (0x34, -10882), (0x38, -27650), (0x40, -3369), (0x42, -4808), (0x44, -12663), (0x46, 1987), (0x48, 19554), (0x4a, -15309), (0x50, -6226), (0x54, -5053), (0x58, -2907), (0x60, -6226), (0x64, -5053), (0x68, -2907), (0x70, 888), (0x74, -1362), (0x78, -53875)])
  ]

private theorem checkedRows71 : rows71.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows71 := by
  simp only [rows71, Erdos23Certificate100H9Core.rows71, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup71 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged71 B tags = Erdos23Certificate100H9LargeGroup071.group.evaluate B (degreePrunedRootSource B 7 0x8ce2) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8ce2 rows71).evaluate B (degreePrunedRootSource B 7 0x8ce2)
  rw [core_pairScore 0x8ce2 rows71 B _ _ checkedRows71]
  unfold Erdos23Certificate100H9Core.tagged71
  apply core_taggedPairScore_eq B tags valid 0x8ce2 Erdos23Certificate100H9Core.autos71 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8ce2 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK71, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows72 : List (Nat × PairScoredRow 25 7 100 100 0x8ce4) := [
    (54155432697462247092480000000000000, PairScoredRow.ofUpper 0x8ce4),
    (119349627661408186937664000, PairScoredRow.ofMoment 0x8ce4 [(0x0, 266), (0x1, -11403), (0x2, 9117), (0x3, 19457), (0x4, 26117), (0x5, 30068), (0x8, 299), (0x9, -39342), (0xa, -8628), (0xb, 13445), (0x10, -16534), (0x14, 4587), (0x18, -160), (0x20, -16534), (0x24, 4587), (0x28, -160), (0x30, -1233), (0x34, -23245), (0x38, 12732), (0x40, -40), (0x42, 46106), (0x44, -4344), (0x48, -6675), (0x4a, -11745), (0x50, -5057), (0x54, 3395), (0x58, -1281), (0x60, -5057), (0x64, 3395), (0x68, -1281), (0x70, -1921), (0x74, -33223), (0x78, -34843)]),
    (171471192330387606814080000000000000, PairScoredRow.ofCut 0x8ce4 0x5 0x1110111011105050101010001000d00 0x0),
    (45417773850846024862080000, PairScoredRow.ofMoment 0x8ce4 [(0x0, 21344), (0x1, 22288), (0x2, -5748), (0x3, 3315), (0x4, 10588), (0x5, -17545), (0x8, 7053), (0x9, -3588), (0xa, -20392), (0xb, -26974), (0x10, 35718), (0x14, -5096), (0x18, 7344), (0x20, 35718), (0x24, -5096), (0x28, 7344), (0x30, 16074), (0x34, 21135), (0x38, -33863), (0x40, 2513), (0x42, -16633), (0x44, 37303), (0x48, 142), (0x4a, -11340), (0x50, 477), (0x54, -4624), (0x58, 11226), (0x60, 477), (0x64, -4624), (0x68, 11226), (0x70, 4661), (0x74, 16157), (0x78, 20818)]),
    (64845228684072946032000000, PairScoredRow.ofMoment 0x8ce4 [(0x0, 35181), (0x1, -7649), (0x2, -1150), (0x3, 7918), (0x4, 9126), (0x5, 10326), (0x8, 3884), (0x9, -43080), (0xa, -7058), (0xb, -40805), (0x10, -3429), (0x14, 50), (0x18, 3955), (0x20, -3429), (0x24, 50), (0x28, 3955), (0x30, -9648), (0x34, 14651), (0x38, 6794), (0x40, -2026), (0x42, 26679), (0x44, 39326), (0x48, -120), (0x4a, -8601), (0x50, 5394), (0x54, -5993), (0x58, -6022), (0x60, 5394), (0x64, -5993), (0x68, -6022), (0x70, -22299), (0x74, -32288), (0x78, 19404)]),
    (82570400618013297158400000000000000, PairScoredRow.ofCut 0x8ce4 0x74 0x1000105000100010101010f0f 0x0),
    (111725456776631640081216000, PairScoredRow.ofMoment 0x8ce4 [(0x0, -10590), (0x1, -59990), (0x2, 1163), (0x3, 30711), (0x4, -10671), (0x5, 1087), (0x8, 3318), (0x9, 240), (0xa, 518), (0xb, 4941), (0x10, -2867), (0x14, -1047), (0x18, 434), (0x20, -2867), (0x24, -1047), (0x28, 434), (0x30, 1705), (0x34, -6729), (0x38, 53655), (0x40, -6870), (0x42, -21677), (0x44, -28311), (0x48, -4097), (0x4a, 8698), (0x50, -749), (0x54, -2686), (0x58, -16414), (0x60, -749), (0x64, -2686), (0x68, -16414), (0x70, -1280), (0x74, 16658), (0x78, -1752)]),
    (40772002906595870610624000, PairScoredRow.ofMoment 0x8ce4 [(0x0, -31528), (0x1, 17176), (0x2, -20593), (0x3, 1187), (0x4, 764), (0x5, 34534), (0x8, 259), (0x9, -24243), (0xa, -6885), (0xb, 18124), (0x10, -9600), (0x14, 4464), (0x18, -7575), (0x20, -9600), (0x24, 4464), (0x28, -7575), (0x30, 10059), (0x34, -28114), (0x38, 36923), (0x40, -3275), (0x42, 880), (0x44, -24224), (0x48, -901), (0x4a, -36165), (0x50, -7442), (0x54, 21176), (0x58, -5994), (0x60, -7442), (0x64, 21176), (0x68, -5994), (0x70, -217), (0x74, 7100), (0x78, -22311)]),
    (103188633757613205500160000000000000, PairScoredRow.ofCut 0x8ce4 0x7 0x1110111011105010111011001100700 0x0),
    (270442962454467161842560000000000000, PairScoredRow.ofCut 0x8ce4 0x7a 0x1100110011001000100010033b 0x0),
    (16425719857796331741120000, PairScoredRow.ofMoment 0x8ce4 [(0x0, 54127), (0x1, -28509), (0x2, -20655), (0x3, 18344), (0x4, -15242), (0x5, 23296), (0x8, -345), (0x9, 5782), (0xa, 3610), (0xb, 4873), (0x10, -14612), (0x14, 750), (0x18, 7493), (0x20, -14612), (0x24, 750), (0x28, 7493), (0x30, -31868), (0x34, -30005), (0x38, 27225), (0x40, 11661), (0x42, 692), (0x44, -23384), (0x48, 104), (0x4a, -16697), (0x50, 5632), (0x54, -5186), (0x58, 95), (0x60, 5632), (0x64, -5186), (0x68, 95), (0x70, 11304), (0x74, -10435), (0x78, -11639)]),
    (93087835843945573572480000000000000, PairScoredRow.ofCut 0x8ce4 0x5 0x111000100010505010101010101050d 0x0),
    (168839632832297008538880000, PairScoredRow.ofMoment 0x8ce4 [(0x0, -20370), (0x1, -26464), (0x2, -36249), (0x3, 25890), (0x4, 19177), (0x5, 15274), (0x8, -5910), (0x9, 12272), (0xa, -22698), (0xb, -8453), (0x10, -3830), (0x14, 4462), (0x18, -3723), (0x20, -3830), (0x24, 4462), (0x28, -3723), (0x30, 9959), (0x34, -34841), (0x38, 3311), (0x40, 18531), (0x42, 17503), (0x44, 21484), (0x48, 1749), (0x4a, -13945), (0x50, -5716), (0x54, 15568), (0x58, -674), (0x60, -5716), (0x64, 15568), (0x68, -674), (0x70, -11246), (0x74, -40548), (0x78, 21814)]),
    (79048933390981958342400000000000000, PairScoredRow.ofCut 0x8ce4 0xb 0x1110111011105150111000000000110 0x0),
    (371675827312912346628096000, PairScoredRow.ofMoment 0x8ce4 [(0x0, -23039), (0x1, 7471), (0x2, 17393), (0x3, 23147), (0x4, -10963), (0x5, 27531), (0x8, -2234), (0x9, -3038), (0xa, 22933), (0xb, 9386), (0x10, -12537), (0x14, 808), (0x18, 6103), (0x20, -12537), (0x24, 808), (0x28, 6103), (0x30, -4487), (0x34, 23797), (0x38, -25704), (0x40, -3494), (0x42, -8834), (0x44, -19025), (0x48, -4174), (0x4a, 18422), (0x50, -3525), (0x54, -15111), (0x58, -672), (0x60, -3525), (0x64, -15111), (0x68, -672), (0x70, -2242), (0x74, 36079), (0x78, -53229)])
  ]

private theorem checkedRows72 : rows72.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows72 := by
  simp only [rows72, Erdos23Certificate100H9Core.rows72, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup72 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged72 B tags = Erdos23Certificate100H9LargeGroup072.group.evaluate B (degreePrunedRootSource B 7 0x8ce4) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8ce4 rows72).evaluate B (degreePrunedRootSource B 7 0x8ce4)
  rw [core_pairScore 0x8ce4 rows72 B _ _ checkedRows72]
  unfold Erdos23Certificate100H9Core.tagged72
  apply core_taggedPairScore_eq B tags valid 0x8ce4 Erdos23Certificate100H9Core.autos72 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8ce4 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK72, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows73 : List (Nat × PairScoredRow 25 7 100 100 0x8ce6) := [
    (45003031027259050247040000000000000, PairScoredRow.ofCut 0x8ce6 0x3 0x1110111011105110111011001100300 0x0),
    (42844382340868067097600000000000000, PairScoredRow.ofCut 0x8ce6 0x5 0x1110101010105050101010101010d04 0x0),
    (9110027690615351497536000, PairScoredRow.ofMoment 0x8ce6 [(0x0, 6441), (0x1, 35794), (0x2, -31456), (0x3, 746), (0x4, 43737), (0x8, -2004), (0x9, -2496), (0xa, -31521), (0xb, -4766), (0x10, -7228), (0x14, -13908), (0x18, -3019), (0x20, -7228), (0x24, -13908), (0x28, -3019), (0x30, -16977), (0x34, 17637), (0x38, 2618), (0x40, -18485), (0x42, -5308), (0x44, -6572), (0x48, -3105), (0x4a, -8250), (0x50, 10785), (0x54, 5071), (0x58, 12826), (0x60, 10785), (0x64, 5071), (0x68, 12826), (0x70, -9064), (0x74, 4933), (0x78, -49211)]),
    (41749662238990655995584000, PairScoredRow.ofMoment 0x8ce6 [(0x0, 4913), (0x1, -13954), (0x2, 1616), (0x3, 20934), (0x4, 3834), (0x8, 7610), (0x9, 5490), (0xa, -4931), (0xb, -44448), (0x10, 1087), (0x14, -9963), (0x18, 18664), (0x20, 1087), (0x24, -9963), (0x28, 18664), (0x30, -11081), (0x34, -28752), (0x38, 6553), (0x40, 31701), (0x42, -7155), (0x44, 5820), (0x48, 2426), (0x4a, 45482), (0x50, 5340), (0x54, -2579), (0x58, -2188), (0x60, 5340), (0x64, -2579), (0x68, -2188), (0x70, 19721), (0x74, 34948), (0x78, -22204)]),
    (42093987738348074981760000000000000, PairScoredRow.ofCut 0x8ce6 0x46 0x1010101010101000111010101010b02 0x0),
    (186671078377085452106880000, PairScoredRow.ofMoment 0x8ce6 [(0x0, 11072), (0x1, -19171), (0x2, 39021), (0x3, -10665), (0x4, -1141), (0x8, 15976), (0x9, -32331), (0xa, 5419), (0xb, 3534), (0x10, 5453), (0x14, 20483), (0x18, -12593), (0x20, 5453), (0x24, 20483), (0x28, -12593), (0x30, 30211), (0x34, -11219), (0x38, 28552), (0x40, -1091), (0x42, 11541), (0x44, -28604), (0x48, 12224), (0x4a, -5537), (0x50, -4987), (0x54, 24800), (0x58, -20490), (0x60, -4987), (0x64, 24800), (0x68, -20490), (0x70, -10890), (0x74, -6494), (0x78, -6888)]),
    (39051380130682508354304000, PairScoredRow.ofMoment 0x8ce6 [(0x0, -30294), (0x1, 22440), (0x2, 1782), (0x3, -1098), (0x4, -33802), (0x8, -1416), (0x9, -6510), (0xa, -4840), (0xb, 52217), (0x10, -7605), (0x14, 2296), (0x18, -6486), (0x20, -7605), (0x24, 2296), (0x28, -6486), (0x30, -4569), (0x34, 12365), (0x38, 18216), (0x40, -23279), (0x42, -9701), (0x44, -18034), (0x48, -17964), (0x4a, -27469), (0x50, -15469), (0x54, -3146), (0x58, 759), (0x60, -15469), (0x64, -3146), (0x68, 759), (0x70, 27321), (0x74, -3487), (0x78, 24995)]),
    (282940857832432593911040000000000000, PairScoredRow.ofCut 0x8ce6 0xb 0x1110011001101110111001100110010 0x0),
    (60490053754354531181952000, PairScoredRow.ofMoment 0x8ce6 [(0x0, -22774), (0x1, 6544), (0x2, 4525), (0x3, -26946), (0x4, -7170), (0x8, 10807), (0x9, -27882), (0xa, 1499), (0xb, 49169), (0x10, -6776), (0x14, 7566), (0x18, -9131), (0x20, -6776), (0x24, 7566), (0x28, -9131), (0x30, -21228), (0x34, -3221), (0x38, -26024), (0x40, -12164), (0x42, 31565), (0x44, 10084), (0x48, 16016), (0x4a, -12026), (0x50, -26421), (0x54, -11362), (0x58, 607), (0x60, -26421), (0x64, -11362), (0x68, 607), (0x70, 453), (0x74, 1815), (0x78, 22570)])
  ]

private theorem checkedRows73 : rows73.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows73 := by
  simp only [rows73, Erdos23Certificate100H9Core.rows73, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup73 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged73 B tags = Erdos23Certificate100H9LargeGroup073.group.evaluate B (degreePrunedRootSource B 7 0x8ce6) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8ce6 rows73).evaluate B (degreePrunedRootSource B 7 0x8ce6)
  rw [core_pairScore 0x8ce6 rows73 B _ _ checkedRows73]
  unfold Erdos23Certificate100H9Core.tagged73
  apply core_taggedPairScore_eq B tags valid 0x8ce6 Erdos23Certificate100H9Core.autos73 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8ce6 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK73, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows74 : List (Nat × PairScoredRow 25 7 100 100 0x8cec) := [
    (360873697259960753299200000000000000, PairScoredRow.ofLower 0x8cec),
    (386727974615170354763520000000000000, PairScoredRow.ofCut 0x8cec 0x3 0x1110111011105110111011001100100 0x0),
    (104818725855153037284480000000000000, PairScoredRow.ofCut 0x8cec 0x7c 0x4000000010001042f 0x0)
  ]

private theorem checkedRows74 : rows74.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows74 := by
  simp only [rows74, Erdos23Certificate100H9Core.rows74, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup74 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged74 B tags = Erdos23Certificate100H9LargeGroup074.group.evaluate B (degreePrunedRootSource B 7 0x8cec) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8cec rows74).evaluate B (degreePrunedRootSource B 7 0x8cec)
  rw [core_pairScore 0x8cec rows74 B _ _ checkedRows74]
  unfold Erdos23Certificate100H9Core.tagged74
  apply core_taggedPairScore_eq B tags valid 0x8cec Erdos23Certificate100H9Core.autos74 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8cec (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK74, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows75 : List (Nat × PairScoredRow 25 7 100 100 0x8d70) := [
    (501772981392372921960960000000000000, PairScoredRow.ofLower 0x8d70),
    (60515185832611744006080000, PairScoredRow.ofMoment 0x8d70 [(0x0, 6724), (0x1, -19207), (0x2, -638), (0x3, 17721), (0x4, -638), (0x5, 17721), (0x6, 8097), (0x7, -14329), (0x8, -6797), (0x9, 128), (0x10, 2119), (0x12, 4380), (0x18, 14924), (0x20, 2119), (0x24, 4380), (0x28, 14924), (0x30, -1587), (0x38, 1176), (0x40, 5367), (0x42, -3767), (0x44, -3767), (0x46, 29445), (0x48, -139), (0x50, -1059), (0x52, -47216), (0x58, 16459), (0x60, -1059), (0x64, -47216), (0x68, 16459), (0x70, 1933), (0x78, 47038)]),
    (11605491364135206339648000, PairScoredRow.ofMoment 0x8d70 [(0x0, 3054), (0x1, 20612), (0x2, 32991), (0x3, -1761), (0x4, 32991), (0x5, -1761), (0x6, -4525), (0x7, 25708), (0x8, -8620), (0x9, -6852), (0x10, -11531), (0x12, 8081), (0x18, 10829), (0x20, -11531), (0x24, 8081), (0x28, 10829), (0x30, 18280), (0x38, -60), (0x40, -4360), (0x42, -6389), (0x44, -6389), (0x46, -10973), (0x48, -3159), (0x50, -1915), (0x52, 17949), (0x58, -16322), (0x60, -1915), (0x64, 17949), (0x68, -16322), (0x70, 15270), (0x78, -62978)]),
    (131040329161799304567936000, PairScoredRow.ofMoment 0x8d70 [(0x2, 5660), (0x3, 6403), (0x4, -5660), (0x5, -6403), (0x10, -7951), (0x12, -40410), (0x18, -3999), (0x20, 7951), (0x24, 40410), (0x28, 3999), (0x42, -18788), (0x44, 18788), (0x50, -387), (0x52, 21574), (0x58, -48951), (0x60, 387), (0x64, -21574), (0x68, 48951)]),
    (564025562603353806278400000000000000, PairScoredRow.ofCut 0x8d70 0x64 0x1050104010000000105038e 0x0),
    (72152446678036862372928000, PairScoredRow.ofMoment 0x8d70 [(0x0, 5504), (0x1, -19884), (0x2, -7909), (0x3, -38859), (0x4, -7909), (0x5, -38859), (0x6, 33217), (0x7, 11777), (0x8, -5591), (0x9, 62), (0x10, -3463), (0x12, 24331), (0x18, -7567), (0x20, -3463), (0x24, 24331), (0x28, -7567), (0x30, 4493), (0x38, 888), (0x40, 666), (0x42, -7880), (0x44, -7880), (0x46, 40282), (0x48, -25626), (0x50, 33), (0x52, -5710), (0x58, -18941), (0x60, 33), (0x64, -5710), (0x68, -18941), (0x70, 15375), (0x78, 19727)]),
    (198244998483214722576768000, PairScoredRow.ofMoment 0x8d70 [(0x0, -11435), (0x1, 3243), (0x2, -16052), (0x3, 15222), (0x4, -16052), (0x5, 15222), (0x6, -6983), (0x7, -28949), (0x8, 2648), (0x9, 34124), (0x10, 4387), (0x12, -16387), (0x18, 35931), (0x20, 4387), (0x24, -16387), (0x28, 35931), (0x30, 3456), (0x38, -6291), (0x40, -1535), (0x42, 4627), (0x44, 4627), (0x46, 10157), (0x48, -9998), (0x50, 5712), (0x52, 961), (0x58, -30240), (0x60, 5712), (0x64, 961), (0x68, -30240), (0x70, -6700), (0x78, -37727)]),
    (62009151422515618083840000000000000, PairScoredRow.ofCut 0x8d70 0x9 0x10100110005005500010011000500d5 0x0),
    (222549442093331471010816000, PairScoredRow.ofMoment 0x8d70 [(0x0, -13916), (0x1, -15764), (0x2, -3450), (0x3, -21367), (0x4, -3450), (0x5, -21367), (0x6, 9159), (0x7, 18558), (0x8, 12969), (0x9, 44482), (0x10, -27057), (0x12, -11979), (0x18, -12238), (0x20, -27057), (0x24, -11979), (0x28, -12238), (0x30, -5613), (0x38, -10651), (0x40, 452), (0x42, -6113), (0x44, -6113), (0x46, 24351), (0x48, -35507), (0x50, 1566), (0x52, -16575), (0x58, 17364), (0x60, 1566), (0x64, -16575), (0x68, 17364), (0x70, -6335), (0x78, 26906)]),
    (81041973645405495824640000000000000, PairScoredRow.ofCut 0x8d70 0x64 0x1040100010000000105028f 0x0),
    (61920834106609236217536000, PairScoredRow.ofMoment 0x8d70 [(0x0, -17172), (0x1, -1334), (0x2, 1231), (0x3, -34023), (0x4, 1231), (0x5, -34023), (0x6, -40778), (0x7, 11331), (0x8, 8624), (0x9, 16301), (0x10, 5893), (0x12, -429), (0x18, -25163), (0x20, 5893), (0x24, -429), (0x28, -25163), (0x30, -14809), (0x38, 22347), (0x40, 2205), (0x42, 2920), (0x44, 2920), (0x46, -12674), (0x48, -12997), (0x50, 3364), (0x52, 518), (0x58, -5621), (0x60, 3364), (0x64, 518), (0x68, -5621), (0x70, -15884), (0x78, 50088)])
  ]

private theorem checkedRows75 : rows75.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows75 := by
  simp only [rows75, Erdos23Certificate100H9Core.rows75, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup75 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged75 B tags = Erdos23Certificate100H9LargeGroup075.group.evaluate B (degreePrunedRootSource B 7 0x8d70) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8d70 rows75).evaluate B (degreePrunedRootSource B 7 0x8d70)
  rw [core_pairScore 0x8d70 rows75 B _ _ checkedRows75]
  unfold Erdos23Certificate100H9Core.tagged75
  apply core_taggedPairScore_eq B tags valid 0x8d70 Erdos23Certificate100H9Core.autos75 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8d70 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK75, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows76 : List (Nat × PairScoredRow 25 7 100 100 0x8d78) := [
    (55939048637136553405440000000000000, PairScoredRow.ofLower 0x8d78),
    (20777828859490116839040000000000000, PairScoredRow.ofCut 0x8d78 0x13 0x1000111010101510100011100000130 0x0),
    (39277298375715696468480000000000000, PairScoredRow.ofCut 0x8d78 0x7 0x1010111010501010101010101010100 0x0),
    (34249341435522025184064000, PairScoredRow.ofMoment 0x8d78 [(0x0, 15086), (0x1, 2656), (0x2, -11747), (0x3, 34156), (0x4, -11747), (0x5, 34156), (0x6, -2687), (0x7, -8657), (0x8, -26590), (0x10, -9659), (0x12, -232), (0x18, -5339), (0x20, -9659), (0x24, -232), (0x28, -5339), (0x30, 14846), (0x38, -35200), (0x40, 10344), (0x42, -12829), (0x44, -12829), (0x46, 37218), (0x48, -18983), (0x50, 9267), (0x52, -15844), (0x58, 11321), (0x60, 9267), (0x64, -15844), (0x68, 11321), (0x70, 37920), (0x78, -10673)]),
    (37767160993473218039040000000000000, PairScoredRow.ofCut 0x8d78 0x76 0x10001000100010001000100012b 0x0),
    (11532874578633797070528000, PairScoredRow.ofMoment 0x8d78 [(0x0, -11166), (0x1, -7608), (0x2, -2004), (0x3, 34665), (0x4, -2004), (0x5, 34665), (0x6, -16430), (0x7, 10869), (0x8, -29564), (0x10, -2511), (0x12, 6709), (0x18, -5032), (0x20, -2511), (0x24, 6709), (0x28, -5032), (0x30, -32599), (0x38, 24784), (0x40, 846), (0x42, -36639), (0x44, -36639), (0x46, -2831), (0x48, -17967), (0x50, 867), (0x52, -13314), (0x58, 17587), (0x60, 867), (0x64, -13314), (0x68, 17587), (0x70, -820), (0x78, 17945)]),
    (46375687263482160623424000, PairScoredRow.ofMoment 0x8d78 [(0x0, 1442), (0x1, 8544), (0x2, -3660), (0x3, -12494), (0x4, -3660), (0x5, -12494), (0x6, 5804), (0x7, 848), (0x8, -14912), (0x10, 179), (0x12, -23713), (0x18, 13561), (0x20, 179), (0x24, -23713), (0x28, 13561), (0x30, 24676), (0x38, 18209), (0x40, 7119), (0x42, 2776), (0x44, 2776), (0x46, -26702), (0x48, 14249), (0x50, -6039), (0x52, 35305), (0x58, 2757), (0x60, -6039), (0x64, 35305), (0x68, 2757), (0x70, 7547), (0x78, -57238)]),
    (35024790233083554554112000, PairScoredRow.ofMoment 0x8d78 [(0x0, 4162), (0x1, -42660), (0x2, -7201), (0x3, 16522), (0x4, -7201), (0x5, 16522), (0x6, 23166), (0x7, -43025), (0x8, 2482), (0x10, 22111), (0x12, -14142), (0x18, 7590), (0x20, 22111), (0x24, -14142), (0x28, 7590), (0x30, 8272), (0x38, -11986), (0x40, 8279), (0x42, 1815), (0x44, 1815), (0x46, 47425), (0x48, -1171), (0x50, -1894), (0x52, -3453), (0x58, 18170), (0x60, -1894), (0x64, -3453), (0x68, 18170), (0x70, 3914), (0x78, 19538)])
  ]

private theorem checkedRows76 : rows76.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows76 := by
  simp only [rows76, Erdos23Certificate100H9Core.rows76, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup76 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged76 B tags = Erdos23Certificate100H9LargeGroup076.group.evaluate B (degreePrunedRootSource B 7 0x8d78) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8d78 rows76).evaluate B (degreePrunedRootSource B 7 0x8d78)
  rw [core_pairScore 0x8d78 rows76 B _ _ checkedRows76]
  unfold Erdos23Certificate100H9Core.tagged76
  apply core_taggedPairScore_eq B tags valid 0x8d78 Erdos23Certificate100H9Core.autos76 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8d78 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK76, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows77 : List (Nat × PairScoredRow 25 7 100 100 0x8db0) := [
    (398342877709394656684800000000000000, PairScoredRow.ofLower 0x8db0),
    (112123832775707860519104000, PairScoredRow.ofMoment 0x8db0 [(0x0, -28686), (0x1, -39341), (0x2, -41755), (0x3, 10185), (0x4, -3335), (0x5, -9532), (0x6, -23333), (0x7, 9316), (0x8, 11551), (0x9, -245), (0x10, 11551), (0x11, -245), (0x18, -3954), (0x19, 2916), (0x20, 16129), (0x24, -16577), (0x28, -3002), (0x30, -3002), (0x38, 57876), (0x40, 15227), (0x42, -1904), (0x44, -6373), (0x46, 4980), (0x58, 3827), (0x60, 713), (0x64, 12870), (0x78, 19327)]),
    (182029019348720496705984000, PairScoredRow.ofMoment 0x8db0 [(0x0, 21972), (0x1, -27562), (0x2, 4095), (0x3, -3944), (0x4, 3875), (0x5, -13415), (0x6, 3268), (0x7, -10309), (0x8, -2532), (0x9, 532), (0x10, -2532), (0x11, 532), (0x18, 395), (0x19, 573), (0x20, -3643), (0x24, -14842), (0x28, 4842), (0x30, 4842), (0x38, 14907), (0x40, 3749), (0x42, -15925), (0x44, 860), (0x46, 55996), (0x48, 4560), (0x50, 4560), (0x58, 1632), (0x60, 12055), (0x64, 31461), (0x68, 250), (0x70, 250), (0x78, -57562)]),
    (170591409784704927997440000000000000, PairScoredRow.ofCut 0x8db0 0x78 0x4000000010000000ff 0x0),
    (270797415246229514892480000, PairScoredRow.ofMoment 0x8db0 [(0x0, 38650), (0x1, -5457), (0x2, 3451), (0x3, 8962), (0x4, -1727), (0x5, 17612), (0x6, 7128), (0x7, -34837), (0x8, -2596), (0x9, 2233), (0x10, -2596), (0x11, 2233), (0x18, 1019), (0x19, -53819), (0x20, -13437), (0x24, -7232), (0x28, -4237), (0x30, -4237), (0x38, -304), (0x40, 5543), (0x42, -4686), (0x44, -3203), (0x46, 49559), (0x48, -1171), (0x50, -1171), (0x58, -5236), (0x60, -3655), (0x64, 18693), (0x68, 104), (0x70, 104), (0x78, 26547)]),
    (90055771733667749353344000, PairScoredRow.ofMoment 0x8db0 [(0x0, 9692), (0x1, -2202), (0x2, 20166), (0x3, 31850), (0x4, -2515), (0x5, 13675), (0x6, 6967), (0x7, 18799), (0x8, 1703), (0x9, -6872), (0x10, 1703), (0x11, -6872), (0x18, -29336), (0x19, -21716), (0x20, -1165), (0x24, -22821), (0x28, -83), (0x30, -83), (0x38, -44753), (0x40, -5132), (0x42, 3066), (0x44, -2449), (0x46, -6417), (0x48, 2488), (0x50, 2488), (0x58, 34514), (0x60, 13722), (0x64, 35743), (0x68, 3643), (0x70, 3643), (0x78, -33891)]),
    (37680475723546994819712000, PairScoredRow.ofMoment 0x8db0 [(0x0, 36119), (0x1, -6068), (0x2, 9704), (0x3, -26272), (0x4, -926), (0x5, -14948), (0x6, 6757), (0x7, -25039), (0x8, -3847), (0x9, 5030), (0x10, -3847), (0x11, 5030), (0x18, -21398), (0x19, -11647), (0x20, 56464), (0x24, -1779), (0x28, -2882), (0x30, -2882), (0x38, -3210), (0x40, 6243), (0x42, 28041), (0x44, 3410), (0x46, -19581), (0x48, -27386), (0x50, -27386), (0x58, -15052), (0x60, 1815), (0x64, -1860), (0x68, -428), (0x70, -428), (0x78, 11460)]),
    (254703312990273819006720000000000000, PairScoredRow.ofCut 0x8db0 0x19 0x10000110000005500000010000101c4 0x0),
    (45185096278569056217408000, PairScoredRow.ofMoment 0x8db0 [(0x0, -9863), (0x1, 15882), (0x2, 29716), (0x3, -38654), (0x4, -5505), (0x5, 9649), (0x6, 47219), (0x7, -7609), (0x8, 118), (0x9, 6088), (0x10, 118), (0x11, 6088), (0x18, -656), (0x19, -15952), (0x20, 10786), (0x24, -11166), (0x28, 15134), (0x30, 15134), (0x38, 5503), (0x40, 2055), (0x42, -53583), (0x44, -1614), (0x46, -5746), (0x48, -3338), (0x50, -3338), (0x58, -930), (0x60, -3927), (0x64, 23709), (0x68, -2366), (0x70, -2366), (0x78, 16767)]),
    (147528688654731803082048000, PairScoredRow.ofMoment 0x8db0 [(0x0, 47284), (0x1, 19971), (0x2, 3121), (0x3, -8258), (0x4, -1318), (0x5, 11688), (0x6, 10020), (0x7, 55208), (0x8, -1338), (0x9, 2032), (0x10, -1338), (0x11, 2032), (0x18, 7692), (0x19, -28466), (0x20, -48288), (0x24, 1557), (0x28, -6242), (0x30, -6242), (0x38, -5120), (0x40, 9641), (0x42, 2419), (0x44, 17), (0x46, -1787), (0x48, 637), (0x50, 637), (0x58, 7493), (0x60, 6107), (0x64, -6477), (0x68, -14625), (0x70, -14625), (0x78, 3886)]),
    (284255031091783862880000000000000000, PairScoredRow.ofCut 0x8db0 0x39 0x100000005500000000000202dd 0x0),
    (93823931051545507287552000, PairScoredRow.ofMoment 0x8db0 [(0x0, -12091), (0x1, 28870), (0x2, -33996), (0x3, 22087), (0x4, -3330), (0x5, 42475), (0x6, -5342), (0x7, -15262), (0x8, -2707), (0x9, -1852), (0x10, -2707), (0x11, -1852), (0x18, -6978), (0x19, -30807), (0x20, 8442), (0x24, -4285), (0x28, -661), (0x30, -661), (0x38, 30980), (0x40, 8615), (0x42, -34159), (0x44, 1203), (0x46, 8542), (0x48, 1751), (0x50, 1751), (0x58, -11163), (0x60, 1005), (0x64, 15255), (0x68, -2716), (0x70, -2716), (0x78, 39190)]),
    (23943903053518324312128000, PairScoredRow.ofMoment 0x8db0 [(0x0, 16580), (0x1, 14986), (0x2, 23900), (0x3, 17562), (0x4, 19215), (0x5, -37765), (0x6, 1659), (0x7, -1956), (0x8, -425), (0x9, -1093), (0x10, -425), (0x11, -1093), (0x18, -2248), (0x19, -32739), (0x20, 1353), (0x24, 44586), (0x28, 7039), (0x30, 7039), (0x38, -9821), (0x40, -2924), (0x42, 8455), (0x44, -8028), (0x46, -20117), (0x48, 2606), (0x50, 2606), (0x58, -32502), (0x60, -10780), (0x64, -11656), (0x68, -1790), (0x70, -1790), (0x78, 40943)]),
    (246344478378618747093120000000000000, PairScoredRow.ofCut 0x8db0 0x7 0x1000011010101150101010101020201 0x0),
    (218542925421302881956480000000000000, PairScoredRow.ofCut 0x8db0 0x19 0x10101110000005400010111000000d4 0x0),
    (12166189584567913407744000, PairScoredRow.ofMoment 0x8db0 [(0x0, -57984), (0x1, -6683), (0x2, 15269), (0x3, 24026), (0x4, 949), (0x5, -21797), (0x6, 7987), (0x7, 7619), (0x8, -3144), (0x9, 2152), (0x10, -3144), (0x11, 2152), (0x18, 1896), (0x19, 32302), (0x20, -12857), (0x24, 18345), (0x28, -8355), (0x30, -8355), (0x38, 7154), (0x40, -9204), (0x42, -26852), (0x44, -11096), (0x46, -3343), (0x48, -2357), (0x50, -2357), (0x58, -13057), (0x60, -10785), (0x64, -38857), (0x68, 554), (0x70, 554), (0x78, 25844)]),
    (23823885068380053740160000000000000, PairScoredRow.ofCut 0x8db0 0x64 0x101000000030303ef 0x0),
    (81854789832884027969856000, PairScoredRow.ofMoment 0x8db0 [(0x0, -6441), (0x1, -11851), (0x2, 35279), (0x3, 33320), (0x4, -17964), (0x5, 14773), (0x6, 1388), (0x7, -40262), (0x8, -13190), (0x9, 9406), (0x10, -13190), (0x11, 9406), (0x18, -17058), (0x19, 726), (0x20, -7413), (0x24, 5747), (0x28, 16037), (0x30, 16037), (0x38, 9736), (0x40, 143), (0x42, -8277), (0x44, -1349), (0x46, 49595), (0x48, -209), (0x50, -209), (0x58, -14053), (0x60, -2896), (0x64, -6387), (0x68, 7960), (0x70, 7960), (0x78, -29705)])
  ]

private theorem checkedRows77 : rows77.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows77 := by
  simp only [rows77, Erdos23Certificate100H9Core.rows77, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup77 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged77 B tags = Erdos23Certificate100H9LargeGroup077.group.evaluate B (degreePrunedRootSource B 7 0x8db0) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8db0 rows77).evaluate B (degreePrunedRootSource B 7 0x8db0)
  rw [core_pairScore 0x8db0 rows77 B _ _ checkedRows77]
  unfold Erdos23Certificate100H9Core.tagged77
  apply core_taggedPairScore_eq B tags valid 0x8db0 Erdos23Certificate100H9Core.autos77 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8db0 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK77, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows78 : List (Nat × PairScoredRow 25 7 100 100 0x8db2) := [
    (553789774496340822021120000000000000, PairScoredRow.ofLower 0x8db2),
    (149972928888826314311040000000000000, PairScoredRow.ofCut 0x8db2 0x24 0x101010001010145000000000302020c 0x0),
    (277217181188217003888000000000000000, PairScoredRow.ofCut 0x8db2 0x78 0x40000000100002025f 0x0),
    (674438015688227419394304000, PairScoredRow.ofMoment 0x8db2 [(0x0, 11772), (0x1, 31571), (0x2, -17498), (0x3, 7095), (0x4, 7860), (0x6, 5265), (0x8, 3959), (0x9, 39547), (0x10, 3959), (0x11, 39547), (0x18, 8056), (0x19, -1401), (0x20, 7540), (0x24, -3435), (0x28, -22313), (0x30, -22313), (0x38, -23639), (0x40, 3698), (0x42, 4377), (0x44, 13487), (0x46, -18027), (0x48, -7898), (0x50, -7898), (0x58, -8400), (0x60, -7177), (0x64, -13258), (0x68, -36102), (0x70, -36102), (0x78, 607)])
  ]

private theorem checkedRows78 : rows78.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows78 := by
  simp only [rows78, Erdos23Certificate100H9Core.rows78, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup78 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged78 B tags = Erdos23Certificate100H9LargeGroup078.group.evaluate B (degreePrunedRootSource B 7 0x8db2) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8db2 rows78).evaluate B (degreePrunedRootSource B 7 0x8db2)
  rw [core_pairScore 0x8db2 rows78 B _ _ checkedRows78]
  unfold Erdos23Certificate100H9Core.tagged78
  apply core_taggedPairScore_eq B tags valid 0x8db2 Erdos23Certificate100H9Core.autos78 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8db2 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK78, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows79 : List (Nat × PairScoredRow 25 7 100 100 0x8db8) := [
    (660596973755108425136640000000000000, PairScoredRow.ofLower 0x8db8),
    (175773077473054936267008000, PairScoredRow.ofMoment 0x8db8 [(0x0, -8584), (0x1, -30338), (0x2, 152), (0x3, 34943), (0x4, -6952), (0x5, -35402), (0x6, -27613), (0x7, 12131), (0x8, -7232), (0x10, 229), (0x11, -44), (0x18, -8663), (0x20, 15862), (0x24, 8921), (0x28, 5427), (0x30, -13154), (0x38, 22017), (0x40, -1512), (0x42, 10212), (0x44, 1036), (0x46, 10876), (0x48, -15068), (0x50, 1834), (0x58, -37811), (0x60, -1002), (0x64, -18525), (0x68, -12761), (0x70, 757), (0x78, 45102)]),
    (93117769979410047674880000000000000, PairScoredRow.ofCut 0x8db8 0x13 0x1000111010001500100011000000170 0x0),
    (71916014249105254994304000, PairScoredRow.ofMoment 0x8db8 [(0x0, -14065), (0x1, 10702), (0x2, -4393), (0x3, -15912), (0x4, 198), (0x5, -2542), (0x6, -17487), (0x7, -47857), (0x8, -20487), (0x10, 888), (0x11, 27177), (0x18, 8607), (0x20, -2265), (0x24, -15187), (0x28, 9899), (0x30, -19101), (0x38, 22375), (0x40, -3966), (0x42, -5813), (0x44, -4402), (0x46, 10071), (0x48, -6807), (0x50, 1285), (0x58, 13295), (0x60, 13939), (0x64, 39202), (0x68, -18917), (0x70, 7936), (0x78, -42816)]),
    (32756600027332678387968000, PairScoredRow.ofMoment 0x8db8 [(0x0, -9954), (0x1, 17883), (0x2, 24952), (0x3, 3419), (0x4, 5692), (0x5, -18732), (0x6, 13297), (0x7, -32938), (0x8, -6764), (0x10, -3546), (0x11, -15337), (0x18, 26377), (0x20, 214), (0x24, 6205), (0x28, 4299), (0x30, 6383), (0x38, 36870), (0x40, -8526), (0x42, 17023), (0x44, 3417), (0x46, 16584), (0x48, 15767), (0x50, 4283), (0x58, -19304), (0x60, -1614), (0x64, 8746), (0x68, 24547), (0x70, 4281), (0x78, -53541)]),
    (264904308519175630077696000, PairScoredRow.ofMoment 0x8db8 [(0x0, 12889), (0x1, -4622), (0x2, 31958), (0x3, 32127), (0x4, -3756), (0x5, -3533), (0x6, -8174), (0x7, 18173), (0x8, 21715), (0x10, -8596), (0x11, -57662), (0x18, -29960), (0x20, 1734), (0x24, 9819), (0x28, 8931), (0x30, -25809), (0x38, 5531), (0x40, -1969), (0x42, -7900), (0x44, 9610), (0x46, -2670), (0x48, 16872), (0x50, 3789), (0x58, 14301), (0x60, -2006), (0x64, 15647), (0x68, 23894), (0x70, 1210), (0x78, 14181)]),
    (131730126175967310085248000, PairScoredRow.ofMoment 0x8db8 [(0x0, 15365), (0x1, 863), (0x2, -3705), (0x3, -9501), (0x4, 1823), (0x5, -11444), (0x6, 4388), (0x7, 53337), (0x8, 20017), (0x10, -10246), (0x11, -7921), (0x18, 20188), (0x20, 8829), (0x24, 25672), (0x28, 31582), (0x30, -29594), (0x38, 6893), (0x40, 11366), (0x42, -13085), (0x44, -4775), (0x46, -40906), (0x48, 26), (0x50, -13106), (0x58, -11557), (0x60, -2444), (0x64, 11946), (0x68, 8274), (0x70, -15945), (0x78, -15932)]),
    (383048057775007034403840000, PairScoredRow.ofMoment 0x8db8 [(0x0, 9918), (0x1, 3341), (0x2, 18075), (0x3, 51166), (0x4, 4464), (0x5, -1788), (0x6, 13197), (0x7, -5542), (0x8, 15852), (0x10, -35859), (0x11, -20559), (0x18, 41064), (0x20, 8581), (0x24, -19578), (0x28, 20875), (0x30, -17164), (0x38, -18619), (0x40, -1012), (0x42, 2238), (0x44, 811), (0x46, 18637), (0x48, -4669), (0x50, 3707), (0x58, 3033), (0x60, 1495), (0x64, -26306), (0x68, 1699), (0x70, -16375), (0x78, -13179)])
  ]

private theorem checkedRows79 : rows79.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows79 := by
  simp only [rows79, Erdos23Certificate100H9Core.rows79, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup79 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged79 B tags = Erdos23Certificate100H9LargeGroup079.group.evaluate B (degreePrunedRootSource B 7 0x8db8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8db8 rows79).evaluate B (degreePrunedRootSource B 7 0x8db8)
  rw [core_pairScore 0x8db8 rows79 B _ _ checkedRows79]
  unfold Erdos23Certificate100H9Core.tagged79
  apply core_taggedPairScore_eq B tags valid 0x8db8 Erdos23Certificate100H9Core.autos79 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8db8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK79, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

end Erdos23Certificate100H9
