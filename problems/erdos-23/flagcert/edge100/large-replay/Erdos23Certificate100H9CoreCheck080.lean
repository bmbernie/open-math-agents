import Erdos23Certificate100H9CorePart080
import FlagReplayCorePair
import FlagReplayCoreTagModels
import Erdos23Certificate100H9LargePart080

namespace Erdos23Certificate100H9
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def rows80 : List (Nat × PairScoredRow 25 7 100 100 0x8df8) := [
    (487524295932734188719360000000000000, PairScoredRow.ofUpper 0x8df8),
    (48146496130084154140800000000000000, PairScoredRow.ofCut 0x8df8 0x66 0x1010100010000000101012b 0x0),
    (221982411205067094046080000000000000, PairScoredRow.ofCut 0x8df8 0x78 0x5000000010000000ff 0x0),
    (3273074798585576358528000, PairScoredRow.ofMoment 0x8df8 [(0x0, -5981), (0x1, -10172), (0x2, 5449), (0x3, -3494), (0x4, -11303), (0x5, -22330), (0x6, 21996), (0x7, 23785), (0x8, -3251), (0x10, -3251), (0x18, -12198), (0x20, 5106), (0x24, -35197), (0x28, 23512), (0x30, 23512), (0x38, 20966), (0x40, 4447), (0x42, 31628), (0x44, 697), (0x46, -26757), (0x48, 2652), (0x50, 2652), (0x58, 45790), (0x60, -25601), (0x64, 21143), (0x68, -6699), (0x70, -6699), (0x78, -11106)]),
    (245553673617685441451520000000000000, PairScoredRow.ofCut 0x8df8 0x25 0x101010001010145000000000101014c 0x0),
    (12613601910806908837056000, PairScoredRow.ofMoment 0x8df8 [(0x0, -9277), (0x1, 10420), (0x2, -3381), (0x3, 9443), (0x4, -2345), (0x5, 12379), (0x6, -3894), (0x7, 19953), (0x8, 19716), (0x10, 19716), (0x18, -3028), (0x20, -10745), (0x24, -13705), (0x28, -41434), (0x30, -41434), (0x38, 9858), (0x40, -5410), (0x42, -6733), (0x44, -3239), (0x46, -8110), (0x48, 30273), (0x50, 30273), (0x58, 2183), (0x60, 5540), (0x64, -9474), (0x68, -28917), (0x70, -28917), (0x78, 27033)]),
    (239138834610834966931200000000000000, PairScoredRow.ofCut 0x8df8 0x78 0x5000000010000000fe 0x0),
    (101801964815226073911744000, PairScoredRow.ofMoment 0x8df8 [(0x0, 6119), (0x1, -28489), (0x2, 18678), (0x3, 7264), (0x4, 14118), (0x5, 26167), (0x6, -976), (0x7, -45246), (0x8, -3454), (0x10, -3454), (0x18, -3224), (0x20, -9822), (0x24, 17269), (0x28, -4523), (0x30, -4523), (0x38, 3575), (0x40, 9217), (0x42, -36733), (0x44, -357), (0x46, 55968), (0x48, -2047), (0x50, -2047), (0x58, -7503), (0x60, 11932), (0x64, -16536), (0x68, 7943), (0x70, 7943), (0x78, -12691)])
  ]

private theorem checkedRows80 : rows80.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows80 := by
  simp only [rows80, Erdos23Certificate100H9Core.rows80, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup80 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged80 B tags = Erdos23Certificate100H9LargeGroup080.group.evaluate B (degreePrunedRootSource B 7 0x8df8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x8df8 rows80).evaluate B (degreePrunedRootSource B 7 0x8df8)
  rw [core_pairScore 0x8df8 rows80 B _ _ checkedRows80]
  unfold Erdos23Certificate100H9Core.tagged80
  apply core_taggedPairScore_eq B tags valid 0x8df8 Erdos23Certificate100H9Core.autos80 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x8df8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK80, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows81 : List (Nat × PairScoredRow 25 7 100 100 0x99f8) := [
    (75933605266136988289920000000000000, PairScoredRow.ofLower 0x99f8),
    (22043735066478272916384000, PairScoredRow.ofMoment 0x99f8 [(0x0, 28417), (0x1, 45112), (0x2, 21048), (0x3, -13541), (0x4, 21048), (0x5, -13541), (0x6, -1937), (0x7, 44768), (0x8, 13286), (0x10, 13286), (0x18, 2007), (0x20, -3568), (0x21, -9053), (0x28, -14904), (0x30, -14904), (0x38, 15469), (0x40, 1805), (0x42, 6958), (0x44, 6958), (0x46, -19165), (0x48, 7234), (0x50, 7234), (0x58, -32372), (0x60, -6200), (0x68, -21690), (0x70, -21690), (0x78, -12727)]),
    (155248530907293476452800000000000000, PairScoredRow.ofCut 0x99f8 0x18 0x10101010000005500000003000000e8 0x0),
    (111624063886864742431680000000000000, PairScoredRow.ofCut 0x99f8 0x78 0x3000101ff 0x0),
    (20124878259983260823136000, PairScoredRow.ofMoment 0x99f8 [(0x0, 22889), (0x1, 18755), (0x2, -5771), (0x3, 26404), (0x4, -5771), (0x5, 26404), (0x6, -3041), (0x7, 8482), (0x8, 21550), (0x10, 21550), (0x18, -7334), (0x20, -34172), (0x21, 3810), (0x28, -11461), (0x30, -11461), (0x38, 25621), (0x40, 11232), (0x42, -7985), (0x44, -7985), (0x46, -637), (0x48, -13280), (0x50, -13280), (0x58, -17163), (0x60, 25227), (0x68, -34538), (0x70, -34538), (0x78, -23973)]),
    (77942596217697772102080000000000000, PairScoredRow.ofCut 0x99f8 0x46 0x100000000000000010101030101012b 0x0)
  ]

private theorem checkedRows81 : rows81.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows81 := by
  simp only [rows81, Erdos23Certificate100H9Core.rows81, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup81 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged81 B tags = Erdos23Certificate100H9LargeGroup081.group.evaluate B (degreePrunedRootSource B 7 0x99f8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x99f8 rows81).evaluate B (degreePrunedRootSource B 7 0x99f8)
  rw [core_pairScore 0x99f8 rows81 B _ _ checkedRows81]
  unfold Erdos23Certificate100H9Core.tagged81
  apply core_taggedPairScore_eq B tags valid 0x99f8 Erdos23Certificate100H9Core.autos81 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x99f8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK81, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows82 : List (Nat × PairScoredRow 25 7 100 100 0x9df8) := [
    (26862658071269467642272000, PairScoredRow.ofMoment 0x9df8 [(0x0, -26293), (0x1, 5487), (0x2, -12477), (0x3, 11482), (0x4, -12477), (0x5, 11482), (0x6, -21099), (0x7, -16899), (0x8, -14786), (0x10, -14786), (0x18, -15016), (0x20, -14786), (0x28, -15016), (0x30, -15016), (0x38, 6772), (0x40, 72), (0x42, 3651), (0x44, 3651), (0x46, 55570), (0x48, 8299), (0x50, 8299), (0x58, -9103), (0x60, 8299), (0x68, -9103), (0x70, -9103), (0x78, -54997)]),
    (9689487361395152351040000000000000, PairScoredRow.ofCut 0x9df8 0x47 0x10101010101010103 0x0),
    (26646840691913518751136000, PairScoredRow.ofMoment 0x9df8 [(0x0, 20148), (0x1, 12437), (0x2, -27009), (0x3, 4556), (0x4, -27009), (0x5, 4556), (0x6, 8729), (0x7, 25565), (0x8, -7068), (0x10, -7068), (0x18, 34024), (0x20, -7068), (0x28, 34024), (0x30, 34024), (0x38, 1767), (0x40, -479), (0x42, 1553), (0x44, 1553), (0x46, -51123), (0x48, 549), (0x50, 549), (0x58, 17195), (0x60, 549), (0x68, 17195), (0x70, 17195), (0x78, -8757)]),
    (100211669502406207320960000000000000, PairScoredRow.ofCut 0x9df8 0x78 0x4000000000000000fe 0x0),
    (369773336379833719872000, PairScoredRow.ofMoment 0x9df8 [(0x0, 11259), (0x1, 34589), (0x2, 17504), (0x3, 12020), (0x4, 17504), (0x5, 12020), (0x6, -27007), (0x7, 50923), (0x8, -15309), (0x10, -15309), (0x18, -3303), (0x20, -15309), (0x28, -3303), (0x30, -3303), (0x38, 16548), (0x40, -6335), (0x42, -15732), (0x44, -15732), (0x46, -5285), (0x48, -23), (0x50, -23), (0x58, -6076), (0x60, -23), (0x68, -6076), (0x70, -6076), (0x78, -52622)]),
    (129951181316392543356480000000000000, PairScoredRow.ofCut 0x9df8 0x7 0x1010101010101010101010101010100 0x0),
    (49643729573716793148480000, PairScoredRow.ofMoment 0x9df8 [(0x2, 45735), (0x3, 41922), (0x4, -45735), (0x5, -41922), (0x42, 33924), (0x44, -33924)]),
    (28702762335205147728000000, PairScoredRow.ofMoment 0x9df8 [(0x0, 3514), (0x1, -41854), (0x2, 11028), (0x3, 2637), (0x4, 11028), (0x5, 2637), (0x6, 30920), (0x7, 6813), (0x8, -17113), (0x10, -17113), (0x18, 19742), (0x20, -17113), (0x28, 19742), (0x30, 19742), (0x38, -43668), (0x40, 1213), (0x42, 12883), (0x44, 12883), (0x46, 23963), (0x48, -23295), (0x50, -23295), (0x58, 10524), (0x60, -23295), (0x68, 10524), (0x70, 10524), (0x78, 12399)]),
    (93721633568315650963296000, PairScoredRow.ofMoment 0x9df8 [(0x0, 2205), (0x1, -19580), (0x2, 25392), (0x3, -29400), (0x4, 25392), (0x5, -29400), (0x6, 900), (0x7, 2213), (0x8, -19182), (0x10, -19182), (0x18, 3414), (0x20, -19182), (0x28, 3414), (0x30, 3414), (0x38, 18560), (0x40, 7412), (0x42, 14786), (0x44, 14786), (0x46, 45574), (0x48, -3972), (0x50, -3972), (0x58, 5528), (0x60, -3972), (0x68, 5528), (0x70, 5528), (0x78, -48951)]),
    (2234473211891793690048000, PairScoredRow.ofMoment 0x9df8 [(0x0, -6065), (0x1, -17942), (0x2, 15262), (0x3, 4251), (0x4, 15262), (0x5, 4251), (0x6, 12246), (0x7, 52110), (0x8, -8571), (0x10, -8571), (0x18, 8960), (0x20, -8571), (0x28, 8960), (0x30, 8960), (0x38, -13707), (0x40, -17925), (0x42, 3206), (0x44, 3206), (0x46, 2152), (0x48, -36307), (0x50, -36307), (0x58, -5034), (0x60, -36307), (0x68, -5034), (0x70, -5034), (0x78, 35323)]),
    (10499627589323042016000000000000000, PairScoredRow.ofCut 0x9df8 0x78 0x4000000000000000ff 0x0)
  ]

private theorem checkedRows82 : rows82.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows82 := by
  simp only [rows82, Erdos23Certificate100H9Core.rows82, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup82 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged82 B tags = Erdos23Certificate100H9LargeGroup082.group.evaluate B (degreePrunedRootSource B 7 0x9df8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x9df8 rows82).evaluate B (degreePrunedRootSource B 7 0x9df8)
  rw [core_pairScore 0x9df8 rows82 B _ _ checkedRows82]
  unfold Erdos23Certificate100H9Core.tagged82
  apply core_taggedPairScore_eq B tags valid 0x9df8 Erdos23Certificate100H9Core.autos82 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x9df8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK82, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows83 : List (Nat × PairScoredRow 25 7 100 100 0x18cde) := [
    (8765540410105792827360000000000000, PairScoredRow.ofUpper 0x18cde),
    (5999213978866333922188800, PairScoredRow.ofMoment 0x18cde [(0x1, 70711), (0x2, -70711)]),
    (15470249332568312509920000000000000, PairScoredRow.ofCut 0x18cde 0x7c 0x1000000010001011f 0x0),
    (1472984986560807765460800, PairScoredRow.ofMoment 0x18cde [(0x0, 22452), (0x1, 3405), (0x2, 3405), (0x3, -23865), (0x4, 31632), (0x8, 31632), (0xc, 3635), (0x10, 31632), (0x14, 3635), (0x18, 3635), (0x1c, -10945), (0x20, 31632), (0x24, 3635), (0x28, 3635), (0x2c, -10945), (0x30, 3635), (0x34, -10945), (0x38, -10945), (0x3c, -19391), (0x40, 31632), (0x44, 3635), (0x48, 3635), (0x4c, -10945), (0x50, 3635), (0x54, -10945), (0x58, -10945), (0x5c, -19391), (0x60, 3635), (0x64, -10945), (0x68, -10945), (0x6c, -19391), (0x70, -10945), (0x74, -19391), (0x78, -19391), (0x7c, 26272)])
  ]

private theorem checkedRows83 : rows83.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows83 := by
  simp only [rows83, Erdos23Certificate100H9Core.rows83, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup83 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged83 B tags = Erdos23Certificate100H9LargeGroup083.group.evaluate B (degreePrunedRootSource B 7 0x18cde) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18cde rows83).evaluate B (degreePrunedRootSource B 7 0x18cde)
  rw [core_pairScore 0x18cde rows83 B _ _ checkedRows83]
  unfold Erdos23Certificate100H9Core.tagged83
  apply core_taggedPairScore_eq B tags valid 0x18cde Erdos23Certificate100H9Core.autos83 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18cde (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK83, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows84 : List (Nat × PairScoredRow 25 7 100 100 0x18ce0) := [
    (59112682072903514563200000000000000, PairScoredRow.ofUpper 0x18ce0),
    (84785025649621216790640000, PairScoredRow.ofMoment 0x18ce0 [(0x0, 1998), (0x1, -8625), (0x2, -8625), (0x3, -15678), (0x4, -26186), (0x5, -5321), (0x6, -5321), (0x7, -1486), (0x8, -26186), (0x9, -5321), (0xa, -5321), (0xb, -1486), (0x10, -31875), (0x14, 5442), (0x18, 5442), (0x20, -31875), (0x24, 5442), (0x28, 5442), (0x30, 19502), (0x34, 21510), (0x38, 21510), (0x40, -31875), (0x44, 5442), (0x48, 5442), (0x50, 19502), (0x54, 21510), (0x58, 21510), (0x60, 19502), (0x64, 21510), (0x68, 21510), (0x70, 18846), (0x74, 17528), (0x78, 17528)]),
    (108837141948071490270240000000000000, PairScoredRow.ofCut 0x18ce0 0x78 0x1000000010001008ff 0x0),
    (10061870745724992444096000, PairScoredRow.ofMoment 0x18ce0 [(0x4, -19121), (0x5, -3647), (0x6, -3647), (0x7, 49273), (0x8, 19121), (0x9, 3647), (0xa, 3647), (0xb, -49273), (0x14, 11299), (0x18, -11299), (0x24, 11299), (0x28, -11299), (0x34, 9877), (0x38, -9877), (0x44, 11299), (0x48, -11299), (0x54, 9877), (0x58, -9877), (0x64, 9877), (0x68, -9877), (0x74, -38784), (0x78, 38784)]),
    (26551410829054030069920000000000000, PairScoredRow.ofCut 0x18ce0 0x3 0x1110110011001110110011101110200 0x0),
    (71332520021936638201968000, PairScoredRow.ofMoment 0x18ce0 [(0x4, -24323), (0x5, -20986), (0x6, -20986), (0x7, -45868), (0x8, 24323), (0x9, 20986), (0xa, 20986), (0xb, 45868), (0x14, -14554), (0x18, 14554), (0x24, -14554), (0x28, 14554), (0x34, -15421), (0x38, 15421), (0x44, -14554), (0x48, 14554), (0x54, -15421), (0x58, 15421), (0x64, -15421), (0x68, 15421), (0x74, 8650), (0x78, -8650)]),
    (105632029906107628160160000000000000, PairScoredRow.ofCut 0x18ce0 0x70 0x1100000011001100ffe 0x0),
    (11006686772863232940720000, PairScoredRow.ofMoment 0x18ce0 [(0x0, -44791), (0x1, -10296), (0x2, -10296), (0x3, 19525), (0x4, -791), (0x5, -1804), (0x6, -1804), (0x7, 12848), (0x8, -791), (0x9, -1804), (0xa, -1804), (0xb, 12848), (0x10, -11660), (0x14, 6201), (0x18, 6201), (0x20, -11660), (0x24, 6201), (0x28, 6201), (0x30, 12747), (0x34, -11961), (0x38, -11961), (0x40, -11660), (0x44, 6201), (0x48, 6201), (0x50, 12747), (0x54, -11961), (0x58, -11961), (0x60, 12747), (0x64, -11961), (0x68, -11961), (0x70, 4733), (0x74, 50246), (0x78, 50246)]),
    (18824325120149447251584000, PairScoredRow.ofMoment 0x18ce0 [(0x0, -10066), (0x1, 5268), (0x2, 5268), (0x3, 38799), (0x4, 5125), (0x5, 5320), (0x6, 5320), (0x7, 14430), (0x8, 5125), (0x9, 5320), (0xa, 5320), (0xb, 14430), (0x10, -36107), (0x14, 2825), (0x18, 2825), (0x20, -36107), (0x24, 2825), (0x28, 2825), (0x30, 11640), (0x34, 19511), (0x38, 19511), (0x40, -36107), (0x44, 2825), (0x48, 2825), (0x50, 11640), (0x54, 19511), (0x58, 19511), (0x60, 11640), (0x64, 19511), (0x68, 19511), (0x70, -22655), (0x74, -17216), (0x78, -17216)]),
    (24926406492904606129440000, PairScoredRow.ofMoment 0x18ce0 [(0x4, 2170), (0x5, -45801), (0x6, -45801), (0x7, 1718), (0x8, -2170), (0x9, 45801), (0xa, 45801), (0xb, -1718), (0x14, -2698), (0x18, 2698), (0x24, -2698), (0x28, 2698), (0x34, -9902), (0x38, 9902), (0x44, -2698), (0x48, 2698), (0x54, -9902), (0x58, 9902), (0x64, -9902), (0x68, 9902), (0x74, 21929), (0x78, -21929)]),
    (41225310467257415083200000000000000, PairScoredRow.ofCut 0x18ce0 0x78 0xeff 0x0),
    (9433513324895020819920000, PairScoredRow.ofMoment 0x18ce0 [(0x4, 11438), (0x5, 5108), (0x6, 5108), (0x7, -31164), (0x8, -11438), (0x9, -5108), (0xa, -5108), (0xb, 31164), (0x14, -941), (0x18, 941), (0x24, -941), (0x28, 941), (0x34, 35311), (0x38, -35311), (0x44, -941), (0x48, 941), (0x54, 35311), (0x58, -35311), (0x64, 35311), (0x68, -35311), (0x74, -10124), (0x78, 10124)]),
    (40626127708690382979120000, PairScoredRow.ofMoment 0x18ce0 [(0x0, 38953), (0x1, -3710), (0x2, -3710), (0x3, -8734), (0x4, 7506), (0x5, -689), (0x6, -689), (0x7, -45269), (0x8, 7506), (0x9, -689), (0xa, -689), (0xb, -45269), (0x10, 16593), (0x14, 18186), (0x18, 18186), (0x20, 16593), (0x24, 18186), (0x28, 18186), (0x30, -10600), (0x34, -5029), (0x38, -5029), (0x40, 16593), (0x44, 18186), (0x48, 18186), (0x50, -10600), (0x54, -5029), (0x58, -5029), (0x60, -10600), (0x64, -5029), (0x68, -5029), (0x70, -2032), (0x74, 20764), (0x78, 20764)]),
    (3870313508469129328992000, PairScoredRow.ofMoment 0x18ce0 [(0x0, 32193), (0x1, 19896), (0x2, 19896), (0x3, -62114), (0x4, 12319), (0x5, 644), (0x6, 644), (0x7, -26341), (0x8, 12319), (0x9, 644), (0xa, 644), (0xb, -26341), (0x10, 11517), (0x14, 16394), (0x18, 16394), (0x20, 11517), (0x24, 16394), (0x28, 16394), (0x30, 12437), (0x34, 2956), (0x38, 2956), (0x40, 11517), (0x44, 16394), (0x48, 16394), (0x50, 12437), (0x54, 2956), (0x58, 2956), (0x60, 12437), (0x64, 2956), (0x68, 2956), (0x70, -7023), (0x74, -4724), (0x78, -4724)]),
    (94308641893632129322128000, PairScoredRow.ofMoment 0x18ce0 [(0x0, 43060), (0x1, -240), (0x2, -240), (0x3, -3703), (0x4, 8460), (0x5, 1446), (0x6, 1446), (0x7, -39321), (0x8, 8460), (0x9, 1446), (0xa, 1446), (0xb, -39321), (0x10, 2550), (0x14, 20149), (0x18, 20149), (0x20, 2550), (0x24, 20149), (0x28, 20149), (0x30, 5651), (0x34, 18844), (0x38, 18844), (0x40, 2550), (0x44, 20149), (0x48, 20149), (0x50, 5651), (0x54, 18844), (0x58, 18844), (0x60, 5651), (0x64, 18844), (0x68, 18844), (0x70, -3714), (0x74, -9810), (0x78, -9810)])
  ]

private theorem checkedRows84 : rows84.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows84 := by
  simp only [rows84, Erdos23Certificate100H9Core.rows84, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup84 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged84 B tags = Erdos23Certificate100H9LargeGroup084.group.evaluate B (degreePrunedRootSource B 7 0x18ce0) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18ce0 rows84).evaluate B (degreePrunedRootSource B 7 0x18ce0)
  rw [core_pairScore 0x18ce0 rows84 B _ _ checkedRows84]
  unfold Erdos23Certificate100H9Core.tagged84
  apply core_taggedPairScore_eq B tags valid 0x18ce0 Erdos23Certificate100H9Core.autos84 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18ce0 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK84, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows85 : List (Nat × PairScoredRow 25 7 100 100 0x18ce2) := [
    (209036493587631069803520000000000000, PairScoredRow.ofUpper 0x18ce2),
    (260182291481791367673600000000000000, PairScoredRow.ofCut 0x18ce2 0x74 0x100010001000100010001000f4e 0x0),
    (7360255731876753197184000, PairScoredRow.ofMoment 0x18ce2 [(0x0, 5412), (0x1, 21592), (0x2, 34816), (0x3, 5141), (0x4, 29841), (0x6, -20699), (0x8, -2607), (0x9, 45376), (0xa, -14196), (0xb, 4941), (0x10, 7903), (0x14, -4420), (0x18, 672), (0x20, 7903), (0x24, -4420), (0x28, 672), (0x30, -307), (0x34, 881), (0x38, 2469), (0x40, 7903), (0x44, -4420), (0x48, 672), (0x50, -307), (0x54, 881), (0x58, 2469), (0x60, -307), (0x64, 881), (0x68, 2469), (0x70, -4431), (0x74, -17206), (0x78, -63807)]),
    (106099472971390219009920000000000000, PairScoredRow.ofCut 0x18ce2 0xb 0x1110111011101110111011101110014 0x0),
    (3760608670988596582848000, PairScoredRow.ofMoment 0x18ce2 [(0x0, 54106), (0x1, -9409), (0x2, -3085), (0x3, -66107), (0x4, 8950), (0x6, -14232), (0x8, -5972), (0x9, 26508), (0xa, 4069), (0xb, -4026), (0x10, -3109), (0x14, 7828), (0x18, 6694), (0x20, -3109), (0x24, 7828), (0x28, 6694), (0x30, 6265), (0x34, 14094), (0x38, -916), (0x40, -3109), (0x44, 7828), (0x48, 6694), (0x50, 6265), (0x54, 14094), (0x58, -916), (0x60, 6265), (0x64, 14094), (0x68, -916), (0x70, 19412), (0x74, -8611), (0x78, -6024)]),
    (145722897211798761949248000, PairScoredRow.ofMoment 0x18ce2 [(0x0, -10085), (0x1, 16003), (0x2, -7150), (0x3, -4622), (0x4, -31588), (0x6, -14913), (0x8, 1800), (0x9, 4127), (0xa, -19841), (0xb, 13926), (0x10, -34570), (0x14, -17276), (0x18, -3335), (0x20, -34570), (0x24, -17276), (0x28, -3335), (0x30, 5974), (0x34, 15410), (0x38, 20527), (0x40, -34570), (0x44, -17276), (0x48, -3335), (0x50, 5974), (0x54, 15410), (0x58, 20527), (0x60, 5974), (0x64, 15410), (0x68, 20527), (0x70, -4703), (0x74, 17909), (0x78, 28307)]),
    (13087184303175245303040000000000000, PairScoredRow.ofCut 0x18ce2 0x7 0x1110111011101010111010101010200 0x0),
    (68091042299764734243840000, PairScoredRow.ofMoment 0x18ce2 [(0x0, -27351), (0x1, -23798), (0x2, -36458), (0x3, -1559), (0x4, -26583), (0x6, -15949), (0x8, 8202), (0x9, 11926), (0xa, 46260), (0xb, -6214), (0x10, 3539), (0x14, -10927), (0x18, -14078), (0x20, 3539), (0x24, -10927), (0x28, -14078), (0x30, 5443), (0x34, 5106), (0x38, 26142), (0x40, 3539), (0x44, -10927), (0x48, -14078), (0x50, 5443), (0x54, 5106), (0x58, 26142), (0x60, 5443), (0x64, 5106), (0x68, 26142), (0x70, -2937), (0x74, 23919), (0x78, 14709)]),
    (66671173923204276074880000000000000, PairScoredRow.ofCut 0x18ce2 0x7e 0x11000000110011021f 0x0),
    (76747966595440133938560000000000000, PairScoredRow.ofCut 0x18ce2 0x79 0x1000100010001000100010045d 0x0),
    (22007171391629341180032000, PairScoredRow.ofMoment 0x18ce2 [(0x0, -17910), (0x1, -2667), (0x2, 5312), (0x3, 12383), (0x4, -11828), (0x6, 8796), (0x8, 2795), (0x9, -15785), (0xa, 7269), (0xb, 60511), (0x10, -9452), (0x14, -16478), (0x18, 1052), (0x20, -9452), (0x24, -16478), (0x28, 1052), (0x30, -1340), (0x34, -15212), (0x38, -26796), (0x40, -9452), (0x44, -16478), (0x48, 1052), (0x50, -1340), (0x54, -15212), (0x58, -26796), (0x60, -1340), (0x64, -15212), (0x68, -26796), (0x70, -4586), (0x74, 34763), (0x78, -11519)]),
    (38569737259190782592640000000000000, PairScoredRow.ofCut 0x18ce2 0x74 0x100010001000100010001000e44 0x0),
    (122581817073963737700672000, PairScoredRow.ofMoment 0x18ce2 [(0x0, -28212), (0x1, -29019), (0x2, -3801), (0x3, 27014), (0x4, -4881), (0x6, -2124), (0x8, 2988), (0x9, -56929), (0xa, 10738), (0xb, 3306), (0x10, 17112), (0x14, 4955), (0x18, -610), (0x20, 17112), (0x24, 4955), (0x28, -610), (0x30, 12120), (0x34, -13070), (0x38, -9002), (0x40, 17112), (0x44, 4955), (0x48, -610), (0x50, 12120), (0x54, -13070), (0x58, -9002), (0x60, 12120), (0x64, -13070), (0x68, -9002), (0x70, -3011), (0x74, 36802), (0x78, 26465)]),
    (145910862392133121557120000000000000, PairScoredRow.ofCut 0x18ce2 0x78 0x10001000100010001000100c5c 0x0),
    (62030250314340343846272000, PairScoredRow.ofMoment 0x18ce2 [(0x0, 8601), (0x1, 19271), (0x2, -6940), (0x3, -15570), (0x4, -26194), (0x6, -22964), (0x8, -2142), (0x9, -1948), (0xa, -4334), (0xb, 33106), (0x10, -15454), (0x14, 2189), (0x18, 737), (0x20, -15454), (0x24, 2189), (0x28, 737), (0x30, -18904), (0x34, -19595), (0x38, -10694), (0x40, -15454), (0x44, 2189), (0x48, 737), (0x50, -18904), (0x54, -19595), (0x58, -10694), (0x60, -18904), (0x64, -19595), (0x68, -10694), (0x70, -20928), (0x74, 28756), (0x78, 48611)])
  ]

private theorem checkedRows85 : rows85.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows85 := by
  simp only [rows85, Erdos23Certificate100H9Core.rows85, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup85 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged85 B tags = Erdos23Certificate100H9LargeGroup085.group.evaluate B (degreePrunedRootSource B 7 0x18ce2) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18ce2 rows85).evaluate B (degreePrunedRootSource B 7 0x18ce2)
  rw [core_pairScore 0x18ce2 rows85 B _ _ checkedRows85]
  unfold Erdos23Certificate100H9Core.tagged85
  apply core_taggedPairScore_eq B tags valid 0x18ce2 Erdos23Certificate100H9Core.autos85 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18ce2 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK85, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows86 : List (Nat × PairScoredRow 25 7 100 100 0x18ce6) := [
    (121919174831208032530560000000000000, PairScoredRow.ofLower 0x18ce6),
    (10973199290629797225312000, PairScoredRow.ofMoment 0x18ce6 [(0x10, -16159), (0x14, -7224), (0x18, 2097), (0x20, 42284), (0x24, 18902), (0x28, -5486), (0x30, -16827), (0x34, 1453), (0x38, 37188), (0x40, -26125), (0x44, -11678), (0x48, 3390), (0x50, 27235), (0x54, -2351), (0x58, -60191), (0x60, -10408), (0x64, 899), (0x68, 23003)]),
    (76185933942433663656000000000000000, PairScoredRow.ofCut 0x18ce6 0xb 0x1110011001100110011001100110010 0x0),
    (123119296593551066978400000, PairScoredRow.ofMoment 0x18ce6 [(0x1, -53408), (0x2, 53408), (0x9, -46342), (0xa, 46342)]),
    (17368972407912716236800000000000000, PairScoredRow.ofCut 0x18ce6 0x78 0x100010001000100011001f 0x0),
    (2714723395138351544640000, PairScoredRow.ofMoment 0x18ce6 [(0x0, -18126), (0x1, 204), (0x2, 204), (0x3, -37059), (0x4, 7270), (0x8, 9850), (0x9, -10641), (0xa, -10641), (0xb, 32214), (0x10, 9098), (0x14, 19792), (0x18, 15722), (0x20, 9098), (0x24, 19792), (0x28, 15722), (0x30, -31896), (0x34, -9609), (0x38, -17144), (0x40, 9098), (0x44, 19792), (0x48, 15722), (0x50, -31896), (0x54, -9609), (0x58, -17144), (0x60, -31896), (0x64, -9609), (0x68, -17144), (0x70, -18579), (0x74, 6122), (0x78, 11203)]),
    (37086832415162329334304000, PairScoredRow.ofMoment 0x18ce6 [(0x0, 6223), (0x1, -29088), (0x2, -29088), (0x3, -22813), (0x4, 33585), (0x8, 19825), (0x9, 6904), (0xa, 6904), (0xb, -19575), (0x10, -22650), (0x14, 16517), (0x18, 6738), (0x20, -22650), (0x24, 16517), (0x28, 6738), (0x30, -749), (0x34, 25473), (0x38, 10531), (0x40, -22650), (0x44, 16517), (0x48, 6738), (0x50, -749), (0x54, 25473), (0x58, 10531), (0x60, -749), (0x64, 25473), (0x68, 10531), (0x70, -5625), (0x74, 28205), (0x78, -12129)]),
    (61844493955568178254400000000000000, PairScoredRow.ofCut 0x18ce6 0x74 0x100010001000100010001000f0e 0x0),
    (4072609019399425975008000, PairScoredRow.ofMoment 0x18ce6 [(0x0, -7874), (0x1, 13771), (0x2, 13771), (0x3, -19832), (0x4, -11287), (0x8, 12543), (0x9, 3424), (0xa, 3424), (0xb, 34287), (0x10, 30019), (0x14, -14855), (0x18, 19674), (0x20, 30019), (0x24, -14855), (0x28, 19674), (0x30, -10331), (0x34, -25576), (0x38, -11437), (0x40, 30019), (0x44, -14855), (0x48, 19674), (0x50, -10331), (0x54, -25576), (0x58, -11437), (0x60, -10331), (0x64, -25576), (0x68, -11437), (0x70, -1510), (0x74, 21381), (0x78, -4518)]),
    (61478213991087720339744000, PairScoredRow.ofMoment 0x18ce6 [(0x0, -22428), (0x1, -15117), (0x2, -15117), (0x3, 8768), (0x4, 38029), (0x8, -6237), (0x9, 11142), (0xa, 11142), (0xb, -17546), (0x10, -19485), (0x14, 23498), (0x18, -595), (0x20, -19485), (0x24, 23498), (0x28, -595), (0x30, -30549), (0x34, 14980), (0x38, -4434), (0x40, -19485), (0x44, 23498), (0x48, -595), (0x50, -30549), (0x54, 14980), (0x58, -4434), (0x60, -30549), (0x64, 14980), (0x68, -4434), (0x70, -9623), (0x74, 19804), (0x78, -10422)])
  ]

private theorem checkedRows86 : rows86.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows86 := by
  simp only [rows86, Erdos23Certificate100H9Core.rows86, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup86 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged86 B tags = Erdos23Certificate100H9LargeGroup086.group.evaluate B (degreePrunedRootSource B 7 0x18ce6) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18ce6 rows86).evaluate B (degreePrunedRootSource B 7 0x18ce6)
  rw [core_pairScore 0x18ce6 rows86 B _ _ checkedRows86]
  unfold Erdos23Certificate100H9Core.tagged86
  apply core_taggedPairScore_eq B tags valid 0x18ce6 Erdos23Certificate100H9Core.autos86 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18ce6 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK86, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows87 : List (Nat × PairScoredRow 25 7 100 100 0x18cec) := [
    (74836940448668726623680000000000000, PairScoredRow.ofCut 0x18cec 0xb 0x1110011001100110011001100110031 0x0),
    (11705911653387395779104000, PairScoredRow.ofMoment 0x18cec [(0x1, -26310), (0x2, 26310), (0x4, -13084), (0x5, -35405), (0x8, 13084), (0xa, 35405), (0x14, 21249), (0x18, -21249), (0x24, 21249), (0x28, -21249), (0x34, 14040), (0x38, -14040), (0x44, 21249), (0x48, -21249), (0x54, 14040), (0x58, -14040), (0x64, 14040), (0x68, -14040), (0x74, -30614), (0x78, 30614)])
  ]

private theorem checkedRows87 : rows87.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows87 := by
  simp only [rows87, Erdos23Certificate100H9Core.rows87, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup87 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged87 B tags = Erdos23Certificate100H9LargeGroup087.group.evaluate B (degreePrunedRootSource B 7 0x18cec) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18cec rows87).evaluate B (degreePrunedRootSource B 7 0x18cec)
  rw [core_pairScore 0x18cec rows87 B _ _ checkedRows87]
  unfold Erdos23Certificate100H9Core.tagged87
  apply core_taggedPairScore_eq B tags valid 0x18cec Erdos23Certificate100H9Core.autos87 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18cec (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK87, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows88 : List (Nat × PairScoredRow 25 7 100 100 0x18d38) := [
    (89340255882974000298240000000000000, PairScoredRow.ofLower 0x18d38),
    (39643559810595222894720000000000000, PairScoredRow.ofCut 0x18d38 0x64 0x10000000101010001010100010f010c 0x0),
    (6112905960377045735136000, PairScoredRow.ofMoment 0x18d38 [(0x0, 22188), (0x1, 159), (0x2, 159), (0x3, 22883), (0x4, -1901), (0x5, 20695), (0x6, 20695), (0x7, -47664), (0x8, -2028), (0x10, -783), (0x11, 5784), (0x12, 5784), (0x13, 15409), (0x18, 46142), (0x20, 4456), (0x24, 11391), (0x28, 4962), (0x30, -8753), (0x38, -11489), (0x40, 4456), (0x44, 11391), (0x48, 4962), (0x50, -8753), (0x58, -11489), (0x60, -21), (0x64, -44533), (0x68, 12374), (0x70, 15078), (0x78, 16865)]),
    (14268313744241467258656000, PairScoredRow.ofMoment 0x18d38 [(0x0, -28217), (0x1, 7579), (0x2, 7579), (0x3, -36402), (0x4, 6543), (0x5, 10165), (0x6, 10165), (0x7, 7080), (0x8, -31607), (0x10, 7603), (0x11, 5760), (0x12, 5760), (0x13, 57890), (0x18, 25080), (0x20, 4652), (0x24, -11985), (0x28, 4158), (0x30, 3510), (0x38, -15076), (0x40, 4652), (0x44, -11985), (0x48, 4158), (0x50, 3510), (0x58, -15076), (0x60, -23669), (0x64, -19362), (0x68, -14779), (0x70, 5310), (0x78, -18294)]),
    (123495496420558992428160000000000000, PairScoredRow.ofCut 0x18d38 0x1b 0x10111000100110001001100000071 0x0),
    (202239415947470329169280000000000000, PairScoredRow.ofCut 0x18d38 0x78 0x1000000010000f00ff 0x0),
    (12469643766483210679680000000000000, PairScoredRow.ofCut 0x18d38 0x64 0x10001000100010001000100010f010c 0x0),
    (38807036689009763623680000, PairScoredRow.ofMoment 0x18d38 [(0x0, -33517), (0x1, 6869), (0x2, 6869), (0x3, -8513), (0x4, -3043), (0x5, 9570), (0x6, 9570), (0x7, 68948), (0x8, -9679), (0x10, 1894), (0x11, -9998), (0x12, -9998), (0x13, 28954), (0x18, -25482), (0x20, -16148), (0x24, 2978), (0x28, -4308), (0x30, 5846), (0x38, -4503), (0x40, -16148), (0x44, 2978), (0x48, -4308), (0x50, 5846), (0x58, -4503), (0x60, -18740), (0x64, -24881), (0x68, -4724), (0x70, -11574), (0x78, -12915)]),
    (21163008013325914938048000, PairScoredRow.ofMoment 0x18d38 [(0x0, 35769), (0x1, 440), (0x2, 440), (0x3, -16589), (0x4, -10479), (0x5, 16907), (0x6, 16907), (0x7, 22714), (0x8, 16023), (0x10, -2132), (0x11, 9726), (0x12, 9726), (0x13, -44045), (0x18, -10429), (0x20, -10936), (0x24, 5377), (0x28, 18175), (0x30, -4207), (0x38, 10919), (0x40, -10936), (0x44, 5377), (0x48, 18175), (0x50, -4207), (0x58, 10919), (0x60, -7605), (0x64, -6625), (0x68, -31066), (0x70, 38433), (0x78, -31191)]),
    (92619814961442394600128000, PairScoredRow.ofMoment 0x18d38 [(0x0, -5944), (0x1, -27020), (0x2, -27020), (0x3, 13486), (0x4, 22886), (0x5, 11176), (0x6, 11176), (0x7, 29782), (0x8, -22272), (0x10, -4878), (0x11, -5112), (0x12, -5112), (0x13, 32860), (0x18, 10619), (0x20, 11171), (0x24, -29856), (0x28, -29304), (0x30, 7052), (0x38, -2416), (0x40, 11171), (0x44, -29856), (0x48, -29304), (0x50, 7052), (0x58, -2416), (0x60, -3942), (0x64, -27490), (0x68, -4978), (0x70, -3557), (0x78, 15092)]),
    (29504764588840475014080000000000000, PairScoredRow.ofCut 0x18d38 0x6c 0x100010000000100000001000f008f 0x0),
    (17467214309861639045184000, PairScoredRow.ofMoment 0x18d38 [(0x0, 1991), (0x1, -8723), (0x2, -8723), (0x3, -6055), (0x4, -33007), (0x5, -21365), (0x6, -21365), (0x7, 12036), (0x8, -18908), (0x10, -12075), (0x11, 35050), (0x12, 35050), (0x13, -4212), (0x18, -10604), (0x20, 9748), (0x24, -12927), (0x28, -26855), (0x30, -2457), (0x38, 10374), (0x40, 9748), (0x44, -12927), (0x48, -26855), (0x50, -2457), (0x58, 10374), (0x60, 15925), (0x64, 39051), (0x68, -16368), (0x70, 13659), (0x78, -11935)]),
    (183750984528139308551040000000000000, PairScoredRow.ofCut 0x18d38 0x6c 0x100010101000001010000010f008e 0x0),
    (27482424381068850990720000000000000, PairScoredRow.ofCut 0x18d38 0x78 0x801ff 0x0),
    (160133746183296215742720000, PairScoredRow.ofMoment 0x18d38 [(0x0, -34463), (0x1, 1163), (0x2, 1163), (0x3, 8710), (0x4, 16142), (0x5, -24628), (0x6, -24628), (0x7, 14237), (0x8, -30868), (0x10, -2534), (0x11, 22349), (0x12, 22349), (0x13, -4572), (0x18, -15309), (0x20, -898), (0x24, 2476), (0x28, 5077), (0x30, -1252), (0x38, -2841), (0x40, -898), (0x44, 2476), (0x48, 5077), (0x50, -1252), (0x58, -2841), (0x60, -4165), (0x64, 58149), (0x68, 11251), (0x70, -26126), (0x78, -23480)])
  ]

private theorem checkedRows88 : rows88.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows88 := by
  simp only [rows88, Erdos23Certificate100H9Core.rows88, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup88 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged88 B tags = Erdos23Certificate100H9LargeGroup088.group.evaluate B (degreePrunedRootSource B 7 0x18d38) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18d38 rows88).evaluate B (degreePrunedRootSource B 7 0x18d38)
  rw [core_pairScore 0x18d38 rows88 B _ _ checkedRows88]
  unfold Erdos23Certificate100H9Core.tagged88
  apply core_taggedPairScore_eq B tags valid 0x18d38 Erdos23Certificate100H9Core.autos88 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18d38 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK88, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows89 : List (Nat × PairScoredRow 25 7 100 100 0x18d68) := [
    (58612327936890598975104000, PairScoredRow.ofMoment 0x18d68 [(0x2, 31633), (0x3, -299), (0x4, -31633), (0x5, 299), (0x8, 5168), (0xa, -805), (0x10, 5168), (0x12, -805), (0x18, -5229), (0x1a, 62587), (0x20, -5168), (0x24, 805), (0x38, -141), (0x40, -5168), (0x44, 805), (0x58, -141), (0x60, 5229), (0x64, -62587), (0x68, 141), (0x70, 141)]),
    (58170614399956208414880000000000000, PairScoredRow.ofCut 0x18d68 0x78 0x1000000010000404ff 0x0),
    (55652983506068258106720000000000000, PairScoredRow.ofCut 0x18d68 0x78 0x100000001000000010000000fa 0x0),
    (49965947057189263716000000000000000, PairScoredRow.ofCut 0x18d68 0x7e 0x100000001000000010101012b 0x0),
    (84131090450212657531680000000000000, PairScoredRow.ofCut 0x18d68 0x65 0x1010100010101000505054d 0x0),
    (43890033472882651376784000, PairScoredRow.ofMoment 0x18d68 [(0x0, -7017), (0x1, 8747), (0x2, 10255), (0x3, -33386), (0x4, 10255), (0x5, -33386), (0x6, -33686), (0x7, 21470), (0x8, 1557), (0xa, 18730), (0x10, 1557), (0x12, 18730), (0x18, -1738), (0x1a, -16977), (0x20, 1557), (0x24, 18730), (0x28, -10456), (0x30, -10456), (0x38, -9075), (0x40, 1557), (0x44, 18730), (0x48, -10456), (0x50, -10456), (0x58, -9075), (0x60, -1738), (0x64, -16977), (0x68, -9075), (0x70, -9075), (0x78, 55468)]),
    (78556777561362235877280000000000000, PairScoredRow.ofCut 0x18d68 0x64 0x1010000010100000505059e 0x0),
    (20480301912138064853472000, PairScoredRow.ofMoment 0x18d68 [(0x2, 18040), (0x3, -12997), (0x4, -18040), (0x5, 12997), (0x8, 6865), (0xa, -21055), (0x10, 6865), (0x12, -21055), (0x18, -8938), (0x1a, -55796), (0x20, -6865), (0x24, 21055), (0x38, 12878), (0x40, -6865), (0x44, 21055), (0x58, 12878), (0x60, 8938), (0x64, 55796), (0x68, -12878), (0x70, -12878)]),
    (48447278723678528121120000000000000, PairScoredRow.ofCut 0x18d68 0x7e 0x100000001000000010101013f 0x0),
    (38423800444065953040432000, PairScoredRow.ofMoment 0x18d68 [(0x0, 34462), (0x1, -23439), (0x2, -13280), (0x3, -17926), (0x4, -13280), (0x5, -17926), (0x6, 32766), (0x7, -43197), (0x8, 16957), (0xa, -8228), (0x10, 16957), (0x12, -8228), (0x18, -6885), (0x1a, 15077), (0x20, 16957), (0x24, -8228), (0x28, -4073), (0x30, -4073), (0x38, 18122), (0x40, 16957), (0x44, -8228), (0x48, -4073), (0x50, -4073), (0x58, 18122), (0x60, -6885), (0x64, 15077), (0x68, 18122), (0x70, 18122), (0x78, -31266)]),
    (65089588196577459925872000, PairScoredRow.ofMoment 0x18d68 [(0x2, -8059), (0x3, 46015), (0x4, 8059), (0x5, -46015), (0x8, 29849), (0xa, -13879), (0x10, 29849), (0x12, -13879), (0x18, 22351), (0x1a, -9239), (0x20, -29849), (0x24, 13879), (0x38, 5725), (0x40, -29849), (0x44, 13879), (0x58, 5725), (0x60, -22351), (0x64, 9239), (0x68, -5725), (0x70, -5725)])
  ]

private theorem checkedRows89 : rows89.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows89 := by
  simp only [rows89, Erdos23Certificate100H9Core.rows89, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup89 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged89 B tags = Erdos23Certificate100H9LargeGroup089.group.evaluate B (degreePrunedRootSource B 7 0x18d68) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18d68 rows89).evaluate B (degreePrunedRootSource B 7 0x18d68)
  rw [core_pairScore 0x18d68 rows89 B _ _ checkedRows89]
  unfold Erdos23Certificate100H9Core.tagged89
  apply core_taggedPairScore_eq B tags valid 0x18d68 Erdos23Certificate100H9Core.autos89 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18d68 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK89, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

end Erdos23Certificate100H9
