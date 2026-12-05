import Erdos23Certificate100H9CorePart090
import FlagReplayCorePair
import FlagReplayCoreTagModels
import Erdos23Certificate100H9LargePart090

namespace Erdos23Certificate100H9
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def rows90 : List (Nat × PairScoredRow 25 7 100 100 0x18d6c) := [
    (345499964405676947734560000000000000, PairScoredRow.ofCut 0x18d6c 0x7 0x1010111010101010101010105010100 0x0),
    (82050633131790121977024000, PairScoredRow.ofMoment 0x18d6c [(0x2, -30552), (0x3, -30089), (0x4, 30552), (0x5, 30089), (0x8, 24457), (0xa, -12319), (0x10, 24457), (0x12, -12319), (0x18, 2252), (0x1a, -19594), (0x20, -24457), (0x24, 12319), (0x38, 25223), (0x40, -24457), (0x44, 12319), (0x58, 25223), (0x60, -2252), (0x64, 19594), (0x68, -25223), (0x70, -25223)]),
    (5092172775711722652336000, PairScoredRow.ofMoment 0x18d6c [(0x2, 10137), (0x3, 16945), (0x4, -10137), (0x5, -16945), (0x8, 7042), (0xa, 6351), (0x10, 7042), (0x12, 6351), (0x18, 30402), (0x1a, 52662), (0x20, -7042), (0x24, -6351), (0x38, -19139), (0x40, -7042), (0x44, -6351), (0x58, -19139), (0x60, -30402), (0x64, -52662), (0x68, 19139), (0x70, 19139)]),
    (26006864445097880352624000, PairScoredRow.ofMoment 0x18d6c [(0x0, 14769), (0x1, 16856), (0x2, -4372), (0x3, 19972), (0x4, -4372), (0x5, 19972), (0x8, -19909), (0xa, -23416), (0x10, -19909), (0x12, -23416), (0x18, 6090), (0x1a, 11953), (0x20, -19909), (0x24, -23416), (0x28, 12078), (0x30, 12078), (0x38, 15282), (0x40, -19909), (0x44, -23416), (0x48, 12078), (0x50, 12078), (0x58, 15282), (0x60, 6090), (0x64, 11953), (0x68, 15282), (0x70, 15282), (0x78, -54821)]),
    (68198751976750406394768000, PairScoredRow.ofMoment 0x18d6c [(0x0, -13506), (0x1, -26937), (0x2, -12384), (0x3, -23107), (0x4, -12384), (0x5, -23107), (0x8, 64), (0xa, 19725), (0x10, 64), (0x12, 19725), (0x18, 14464), (0x1a, -10559), (0x20, 64), (0x24, 19725), (0x28, -10599), (0x30, -10599), (0x38, 10586), (0x40, 64), (0x44, 19725), (0x48, -10599), (0x50, -10599), (0x58, 10586), (0x60, 14464), (0x64, -10559), (0x68, 10586), (0x70, 10586), (0x78, 67985)]),
    (9925537557673930854816000, PairScoredRow.ofMoment 0x18d6c [(0x0, 2101), (0x1, -42142), (0x2, 16522), (0x3, -23993), (0x4, 16522), (0x5, -23993), (0x8, 8292), (0xa, 30241), (0x10, 8292), (0x12, 30241), (0x18, -8216), (0x1a, 2215), (0x20, 8292), (0x24, 30241), (0x28, -14539), (0x30, -14539), (0x38, -12268), (0x40, 8292), (0x44, 30241), (0x48, -14539), (0x50, -14539), (0x58, -12268), (0x60, -8216), (0x64, 2215), (0x68, -12268), (0x70, -12268), (0x78, 31574)]),
    (41597823068789956768800000, PairScoredRow.ofMoment 0x18d6c [(0x2, -13428), (0x3, -13858), (0x4, 13428), (0x5, 13858), (0x8, -17564), (0xa, -21408), (0x10, -17564), (0x12, -21408), (0x18, -28842), (0x1a, -46537), (0x20, 17564), (0x24, 21408), (0x38, -6944), (0x40, 17564), (0x44, 21408), (0x58, -6944), (0x60, 28842), (0x64, 46537), (0x68, 6944), (0x70, 6944)])
  ]

private theorem checkedRows90 : rows90.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows90 := by
  simp only [rows90, Erdos23Certificate100H9Core.rows90, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup90 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged90 B tags = Erdos23Certificate100H9LargeGroup090.group.evaluate B (degreePrunedRootSource B 7 0x18d6c) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18d6c rows90).evaluate B (degreePrunedRootSource B 7 0x18d6c)
  rw [core_pairScore 0x18d6c rows90 B _ _ checkedRows90]
  unfold Erdos23Certificate100H9Core.tagged90
  apply core_taggedPairScore_eq B tags valid 0x18d6c Erdos23Certificate100H9Core.autos90 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18d6c (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK90, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows91 : List (Nat × PairScoredRow 25 7 100 100 0x18d70) := [
    (131294997196979859492480000000000000, PairScoredRow.ofUpper 0x18d70),
    (90435601182549953151360000000000000, PairScoredRow.ofCut 0x18d70 0x64 0x1000000010000000105028f 0x0),
    (25200184563648940640256000, PairScoredRow.ofMoment 0x18d70 [(0x1, 11078), (0x2, -11078), (0x5, -27290), (0x6, 27290), (0x8, 10724), (0x9, -61248), (0x10, -10724), (0x12, 61248), (0x28, -6989), (0x30, 6989), (0x48, -6989), (0x50, 6989), (0x68, -12980), (0x70, 12980)]),
    (37937953201709794685760000, PairScoredRow.ofMoment 0x18d70 [(0x1, 11335), (0x2, -11335), (0x5, -9950), (0x6, 9950), (0x8, -38930), (0x9, -28901), (0x10, 38930), (0x12, 28901), (0x28, 5385), (0x30, -5385), (0x48, 5385), (0x50, -5385), (0x68, -48618), (0x70, 48618)]),
    (6341547148261821530496000, PairScoredRow.ofMoment 0x18d70 [(0x0, -6552), (0x1, 30276), (0x2, 30276), (0x3, 24913), (0x4, 23670), (0x5, -33470), (0x6, -33470), (0x7, 6417), (0x8, 22099), (0x9, 664), (0x10, 22099), (0x12, 664), (0x18, 28765), (0x20, -9848), (0x24, 27570), (0x28, -8185), (0x30, -8185), (0x38, -2782), (0x40, -9848), (0x44, 27570), (0x48, -8185), (0x50, -8185), (0x58, -2782), (0x60, -13511), (0x64, -13546), (0x68, 2021), (0x70, 2021), (0x78, -22009)]),
    (80224413055299465986880000000000000, PairScoredRow.ofCut 0x18d70 0x64 0x100000101010000010100000105030b 0x0),
    (6038321571389018640960000000000000, PairScoredRow.ofCut 0x18d70 0x64 0x100000001010000010100000105038b 0x0),
    (25538254655233334835744000, PairScoredRow.ofMoment 0x18d70 [(0x0, -18718), (0x1, 19738), (0x2, 19738), (0x3, 47439), (0x4, -3310), (0x5, -2488), (0x6, -2488), (0x7, -11086), (0x8, -12491), (0x9, -23519), (0x10, -12491), (0x12, -23519), (0x18, 11749), (0x20, -18491), (0x24, 33808), (0x28, -4745), (0x30, -4745), (0x38, -7178), (0x40, -18491), (0x44, 33808), (0x48, -4745), (0x50, -4745), (0x58, -7178), (0x60, -319), (0x64, 37237), (0x68, 8284), (0x70, 8284), (0x78, -15183)]),
    (93612750045714265766400000000000000, PairScoredRow.ofCut 0x18d70 0x12 0x10001110000011100000111000002b2 0x0),
    (39251525477464277074944000, PairScoredRow.ofMoment 0x18d70 [(0x0, 803), (0x1, 23032), (0x2, 23032), (0x3, 12716), (0x4, 26362), (0x5, -31041), (0x6, -31041), (0x7, 13243), (0x8, 11474), (0x9, -8808), (0x10, 11474), (0x12, -8808), (0x18, -30051), (0x20, -18210), (0x24, -2141), (0x28, 3170), (0x30, 3170), (0x38, 24967), (0x40, -18210), (0x44, -2141), (0x48, 3170), (0x50, 3170), (0x58, 24967), (0x60, 7098), (0x64, 37471), (0x68, -20258), (0x70, -20258), (0x78, -20572)]),
    (157909442585226143011200000000000000, PairScoredRow.ofCut 0x18d70 0x76 0x10001000101010001000101033b 0x0),
    (29907215229128780521440000, PairScoredRow.ofMoment 0x18d70 [(0x0, 53), (0x1, 22724), (0x2, 22724), (0x3, -8099), (0x4, 22543), (0x5, 6442), (0x6, 6442), (0x7, 40207), (0x8, 2319), (0x9, 908), (0x10, 2319), (0x12, 908), (0x18, -25311), (0x20, 9018), (0x24, -18203), (0x28, 396), (0x30, 396), (0x38, 23060), (0x40, 9018), (0x44, -18203), (0x48, 396), (0x50, 396), (0x58, 23060), (0x60, -36876), (0x64, -35705), (0x68, 26630), (0x70, 26630), (0x78, -9913)])
  ]

private theorem checkedRows91 : rows91.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows91 := by
  simp only [rows91, Erdos23Certificate100H9Core.rows91, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup91 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged91 B tags = Erdos23Certificate100H9LargeGroup091.group.evaluate B (degreePrunedRootSource B 7 0x18d70) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18d70 rows91).evaluate B (degreePrunedRootSource B 7 0x18d70)
  rw [core_pairScore 0x18d70 rows91 B _ _ checkedRows91]
  unfold Erdos23Certificate100H9Core.tagged91
  apply core_taggedPairScore_eq B tags valid 0x18d70 Erdos23Certificate100H9Core.autos91 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18d70 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK91, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows92 : List (Nat × PairScoredRow 25 7 100 100 0x18d78) := [
    (422469724332372474320640000000000000, PairScoredRow.ofUpper 0x18d78),
    (235342809052739233655040000000000000, PairScoredRow.ofCut 0x18d78 0x78 0x1000000010000500ef 0x0),
    (57975564571690519797120000000000000, PairScoredRow.ofCut 0x18d78 0x65 0x100000001010000010100000105014d 0x0),
    (59818268534908597781760000000000000, PairScoredRow.ofCut 0x18d78 0x7 0x1010111010101010101010101000100 0x0),
    (102742789860554225747904000, PairScoredRow.ofMoment 0x18d78 [(0x0, -24954), (0x1, -22844), (0x2, -2106), (0x3, 31094), (0x4, -20111), (0x5, 18633), (0x6, 29867), (0x7, 28583), (0x8, -28641), (0x10, -24071), (0x12, 7373), (0x18, -28711), (0x20, -19993), (0x24, -12504), (0x28, -14368), (0x30, -9390), (0x38, 12178), (0x40, -19993), (0x44, -12504), (0x48, -14368), (0x50, -9390), (0x58, 12178), (0x60, -16056), (0x64, 26071), (0x68, -11068), (0x70, -8261), (0x78, -4347)])
  ]

private theorem checkedRows92 : rows92.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows92 := by
  simp only [rows92, Erdos23Certificate100H9Core.rows92, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup92 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged92 B tags = Erdos23Certificate100H9LargeGroup092.group.evaluate B (degreePrunedRootSource B 7 0x18d78) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18d78 rows92).evaluate B (degreePrunedRootSource B 7 0x18d78)
  rw [core_pairScore 0x18d78 rows92 B _ _ checkedRows92]
  unfold Erdos23Certificate100H9Core.tagged92
  apply core_taggedPairScore_eq B tags valid 0x18d78 Erdos23Certificate100H9Core.autos92 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18d78 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK92, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows93 : List (Nat × PairScoredRow 25 7 100 100 0x18df8) := [
    (70574071185939758088960000000000000, PairScoredRow.ofLower 0x18df8),
    (17078777114167022717232000, PairScoredRow.ofMoment 0x18df8 [(0x0, -36481), (0x1, 17646), (0x2, 17646), (0x3, 7059), (0x4, -696), (0x5, -26801), (0x6, -26801), (0x7, 11814), (0x8, -1395), (0x10, -1395), (0x18, -54634), (0x20, 11585), (0x24, -3189), (0x28, -785), (0x30, -785), (0x38, 3896), (0x40, 11585), (0x44, -3189), (0x48, -785), (0x50, -785), (0x58, 3896), (0x60, 12885), (0x64, 31005), (0x68, -17937), (0x70, -17937), (0x78, 36590)]),
    (619051912764365569104000, PairScoredRow.ofMoment 0x18df8 [(0x0, -9630), (0x1, 11658), (0x2, 11658), (0x3, 49179), (0x4, -10132), (0x5, 23529), (0x6, 23529), (0x7, 24979), (0x8, -27789), (0x10, -27789), (0x18, -33), (0x20, 3207), (0x24, -35128), (0x28, 215), (0x30, 215), (0x38, -11766), (0x40, 3207), (0x44, -35128), (0x48, 215), (0x50, 215), (0x58, -11766), (0x60, 992), (0x64, -16925), (0x68, 5040), (0x70, 5040), (0x78, -27106)]),
    (194688778957299168696000000000000000, PairScoredRow.ofCut 0x18df8 0x7 0x1010111010101010101010101000100 0x0),
    (134323004229715089136656000, PairScoredRow.ofMoment 0x18df8 [(0x8, -39015), (0x10, 39015), (0x28, -39537), (0x30, 39537), (0x48, -39537), (0x50, 39537), (0x68, -18750), (0x70, 18750)]),
    (54637513369865957827296000, PairScoredRow.ofMoment 0x18df8 [(0x0, 11430), (0x1, 2938), (0x2, 2938), (0x3, -1784), (0x4, 11782), (0x5, 27281), (0x6, 27281), (0x7, 16561), (0x8, -14253), (0x10, -14253), (0x18, -22179), (0x20, -21294), (0x24, 14616), (0x28, -9561), (0x30, -9561), (0x38, -7884), (0x40, -21294), (0x44, 14616), (0x48, -9561), (0x50, -9561), (0x58, -7884), (0x60, 20405), (0x64, 23350), (0x68, -17429), (0x70, -17429), (0x78, -60464)]),
    (31114591061647442923728000, PairScoredRow.ofMoment 0x18df8 [(0x0, 37040), (0x1, 5669), (0x2, 5669), (0x3, 38434), (0x4, -14610), (0x5, 18960), (0x6, 18960), (0x7, -18533), (0x8, -18682), (0x10, -18682), (0x18, 20189), (0x20, -10478), (0x24, -23672), (0x28, 2244), (0x30, 2244), (0x38, -2685), (0x40, -10478), (0x44, -23672), (0x48, 2244), (0x50, 2244), (0x58, -2685), (0x60, -5453), (0x64, -18881), (0x68, 20546), (0x70, 20546), (0x78, -45822)])
  ]

private theorem checkedRows93 : rows93.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows93 := by
  simp only [rows93, Erdos23Certificate100H9Core.rows93, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup93 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged93 B tags = Erdos23Certificate100H9LargeGroup093.group.evaluate B (degreePrunedRootSource B 7 0x18df8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x18df8 rows93).evaluate B (degreePrunedRootSource B 7 0x18df8)
  rw [core_pairScore 0x18df8 rows93 B _ _ checkedRows93]
  unfold Erdos23Certificate100H9Core.tagged93
  apply core_taggedPairScore_eq B tags valid 0x18df8 Erdos23Certificate100H9Core.autos93 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x18df8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK93, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows94 : List (Nat × PairScoredRow 25 7 100 100 0x19256) := [
    (238064437659301786874880000000000000, PairScoredRow.ofUpper 0x19256),
    (595324975681980787541760000000000000, PairScoredRow.ofCut 0x19256 0x3 0x10101001111100005030100111100 0x0),
    (410818611842908131582720000000000000, PairScoredRow.ofCut 0x19256 0x16 0x10101000111010001030b00000302 0x0),
    (157977789927888592392192000, PairScoredRow.ofMoment 0x19256 [(0x1, 7786), (0x2, -7786), (0x8, 29710), (0x9, 21931), (0xc, 33695), (0x10, -29710), (0x12, -21931), (0x14, -33695), (0x21, 10127), (0x22, -10127), (0x28, 9600), (0x29, 20821), (0x30, -9600), (0x32, -20821), (0x48, 9315), (0x4c, 29550), (0x50, -9315), (0x54, -29550), (0x68, 29193), (0x70, -29193)]),
    (301557175865834444962560000000000000, PairScoredRow.ofCut 0x19256 0x54 0x100000000000004030f0000130e 0x0),
    (11365896506861680217280000, PairScoredRow.ofMoment 0x19256 [(0x0, 37155), (0x1, 5415), (0x2, 5415), (0x3, -33), (0x4, 32593), (0x8, 6824), (0x9, -28696), (0xc, 19206), (0x10, 6824), (0x12, -28696), (0x14, 19206), (0x20, 15720), (0x21, -1972), (0x22, -1972), (0x23, -55147), (0x28, 7326), (0x29, 2000), (0x30, 7326), (0x32, 2000), (0x40, 22352), (0x44, 12750), (0x48, -223), (0x4c, 11789), (0x50, -223), (0x54, 11789), (0x60, 15042), (0x68, -14880), (0x70, -14880)])
  ]

private theorem checkedRows94 : rows94.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows94 := by
  simp only [rows94, Erdos23Certificate100H9Core.rows94, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup94 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged94 B tags = Erdos23Certificate100H9LargeGroup094.group.evaluate B (degreePrunedRootSource B 7 0x19256) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x19256 rows94).evaluate B (degreePrunedRootSource B 7 0x19256)
  rw [core_pairScore 0x19256 rows94 B _ _ checkedRows94]
  unfold Erdos23Certificate100H9Core.tagged94
  apply core_taggedPairScore_eq B tags valid 0x19256 Erdos23Certificate100H9Core.autos94 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x19256 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK94, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows95 : List (Nat × PairScoredRow 25 7 100 100 0x195b8) := [
    (75272207196338567923200000, PairScoredRow.ofMoment 0x195b8 [(0x0, 11214), (0x1, 10729), (0x2, 10729), (0x3, -19597), (0x4, 10729), (0x5, -19597), (0x6, -19597), (0x7, -55933), (0x8, 41606), (0x10, -720), (0x11, 8524), (0x18, -16876), (0x20, -720), (0x22, 8524), (0x28, -16876), (0x30, 1989), (0x38, 12663), (0x40, -720), (0x44, 8524), (0x48, -16876), (0x50, 1989), (0x58, 12663), (0x60, 1989), (0x68, 12663), (0x70, 41169), (0x78, -15983)]),
    (36236477854586417329152000, PairScoredRow.ofMoment 0x195b8 [(0x0, 5300), (0x1, -16869), (0x2, -16869), (0x3, -22956), (0x4, -16869), (0x5, -22956), (0x6, -22956), (0x7, -33243), (0x8, 57301), (0x10, -596), (0x11, 6867), (0x18, -744), (0x20, -596), (0x22, 6867), (0x28, -744), (0x30, -6285), (0x38, 11451), (0x40, -596), (0x44, 6867), (0x48, -744), (0x50, -6285), (0x58, 11451), (0x60, -6285), (0x68, 11451), (0x70, -30895), (0x78, 39220)]),
    (26684706422562147398208000, PairScoredRow.ofMoment 0x195b8 [(0x1, -6416), (0x2, 5657), (0x3, 3160), (0x4, 760), (0x5, 23528), (0x6, -26688), (0x10, 6109), (0x11, 31188), (0x18, -9180), (0x20, -5386), (0x22, -27495), (0x28, 8093), (0x30, 70), (0x38, 7236), (0x40, -723), (0x44, -3693), (0x48, 1087), (0x50, 525), (0x58, 53876), (0x60, -595), (0x68, -61112)]),
    (47151725123243219785152000, PairScoredRow.ofMoment 0x195b8 [(0x0, 711), (0x1, -11585), (0x2, -11585), (0x3, 20851), (0x4, -11585), (0x5, 20851), (0x6, 20851), (0x7, 4602), (0x8, 45010), (0x10, 7080), (0x11, -10025), (0x18, 27173), (0x20, 7080), (0x22, -10025), (0x28, 27173), (0x30, -28668), (0x38, -8057), (0x40, 7080), (0x44, -10025), (0x48, 27173), (0x50, -28668), (0x58, -8057), (0x60, -28668), (0x68, -8057), (0x70, -23842), (0x78, 18704)]),
    (53996088880622192082240000, PairScoredRow.ofMoment 0x195b8 [(0x0, -44250), (0x1, 10794), (0x2, 10794), (0x3, 14958), (0x4, 10794), (0x5, 14958), (0x6, 14958), (0x7, -17809), (0x8, -8817), (0x10, -15369), (0x11, 7545), (0x18, -26274), (0x20, -15369), (0x22, 7545), (0x28, -26274), (0x30, -6488), (0x38, -637), (0x40, -15369), (0x44, 7545), (0x48, -26274), (0x50, -6488), (0x58, -637), (0x60, -6488), (0x68, -637), (0x70, 54128), (0x78, -24870)]),
    (71308763368040047848768000, PairScoredRow.ofMoment 0x195b8 [(0x0, -2689), (0x1, 3121), (0x2, 3121), (0x3, -27326), (0x4, 3121), (0x5, -27326), (0x6, -27326), (0x7, -33447), (0x8, 53771), (0x10, 8660), (0x11, 2533), (0x18, -11984), (0x20, 8660), (0x22, 2533), (0x28, -11984), (0x30, 20498), (0x38, 23510), (0x40, 8660), (0x44, 2533), (0x48, -11984), (0x50, 20498), (0x58, 23510), (0x60, 20498), (0x68, 23510), (0x70, -10821), (0x78, 1585)])
  ]

private theorem checkedRows95 : rows95.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows95 := by
  simp only [rows95, Erdos23Certificate100H9Core.rows95, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup95 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged95 B tags = Erdos23Certificate100H9LargeGroup095.group.evaluate B (degreePrunedRootSource B 7 0x195b8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x195b8 rows95).evaluate B (degreePrunedRootSource B 7 0x195b8)
  rw [core_pairScore 0x195b8 rows95 B _ _ checkedRows95]
  unfold Erdos23Certificate100H9Core.tagged95
  apply core_taggedPairScore_eq B tags valid 0x195b8 Erdos23Certificate100H9Core.autos95 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x195b8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK95, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows96 : List (Nat × PairScoredRow 25 7 100 100 0x195f8) := [
    (56064224723561249247360000000000000, PairScoredRow.ofCut 0x195f8 0x19 0x10101010000011100000105000000d4 0x0),
    (66283250111891136434880000, PairScoredRow.ofMoment 0x195f8 [(0x0, 4675), (0x1, -3193), (0x2, 35097), (0x3, -44909), (0x4, 35097), (0x5, -44909), (0x6, -12839), (0x7, 11858), (0x8, 7058), (0x10, 7058), (0x18, -7154), (0x20, 17523), (0x22, 18243), (0x28, 2865), (0x30, 2865), (0x38, 1714), (0x40, 17523), (0x44, 18243), (0x48, 2865), (0x50, 2865), (0x58, 1714), (0x60, 19063), (0x68, -21769), (0x70, -21769), (0x78, -19618)]),
    (23198594558245413753600000, PairScoredRow.ofMoment 0x195f8 [(0x0, 5975), (0x1, 3665), (0x2, -5077), (0x3, -10475), (0x4, -5077), (0x5, -10475), (0x6, -23642), (0x7, -31822), (0x8, 30289), (0x10, 30289), (0x18, 26831), (0x20, 857), (0x22, -24132), (0x28, 15302), (0x30, 15302), (0x38, 37540), (0x40, 857), (0x44, -24132), (0x48, 15302), (0x50, 15302), (0x58, 37540), (0x60, 12420), (0x68, 558), (0x70, 558), (0x78, 21849)]),
    (51149445175193941344384000, PairScoredRow.ofMoment 0x195f8 [(0x0, 26603), (0x1, -26812), (0x2, -142), (0x3, -1125), (0x4, -142), (0x5, -1125), (0x6, 41699), (0x7, -46662), (0x8, 37565), (0x10, 37565), (0x18, 3195), (0x20, 12038), (0x22, -9620), (0x28, 9037), (0x30, 9037), (0x38, 10265), (0x40, 12038), (0x44, -9620), (0x48, 9037), (0x50, 9037), (0x58, 10265), (0x60, 8127), (0x68, -18713), (0x70, -18713), (0x78, 6587)]),
    (40767233351707132322976000, PairScoredRow.ofMoment 0x195f8 [(0x0, -24449), (0x1, 4105), (0x2, -19712), (0x3, 16835), (0x4, -19712), (0x5, 16835), (0x6, -31614), (0x7, 35488), (0x8, -6556), (0x10, -6556), (0x18, -4327), (0x20, -22484), (0x22, -15275), (0x28, 6742), (0x30, 6742), (0x38, 38586), (0x40, -22484), (0x44, -15275), (0x48, 6742), (0x50, 6742), (0x58, 38586), (0x60, -994), (0x68, -15127), (0x70, -15127), (0x78, 24122)]),
    (2016622748864996572608000, PairScoredRow.ofMoment 0x195f8 [(0x0, 6182), (0x1, 34376), (0x2, 23016), (0x3, -39944), (0x4, 23016), (0x5, -39944), (0x6, -52026), (0x7, 20888), (0x8, 10828), (0x10, 10828), (0x18, 17749), (0x20, 8341), (0x22, -2269), (0x28, 5197), (0x30, 5197), (0x38, 10616), (0x40, 8341), (0x44, -2269), (0x48, 5197), (0x50, 5197), (0x58, 10616), (0x60, -1774), (0x68, 4460), (0x70, 4460), (0x78, -17637)])
  ]

private theorem checkedRows96 : rows96.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows96 := by
  simp only [rows96, Erdos23Certificate100H9Core.rows96, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup96 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged96 B tags = Erdos23Certificate100H9LargeGroup096.group.evaluate B (degreePrunedRootSource B 7 0x195f8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x195f8 rows96).evaluate B (degreePrunedRootSource B 7 0x195f8)
  rw [core_pairScore 0x195f8 rows96 B _ _ checkedRows96]
  unfold Erdos23Certificate100H9Core.tagged96
  apply core_taggedPairScore_eq B tags valid 0x195f8 Erdos23Certificate100H9Core.autos96 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x195f8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK96, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows97 : List (Nat × PairScoredRow 25 7 100 100 0x19604) := [
    (416911753003922868472704000000000000, PairScoredRow.ofUpper 0x19604),
    (20740796610728502338553600, PairScoredRow.ofMoment 0x19604 [(0xb, -40855), (0xd, -29925), (0x13, 40855), (0x15, 29925), (0x2a, 4675), (0x32, -4675), (0x4c, 22360), (0x54, -22360), (0x68, 43744), (0x70, -43744)]),
    (19256129465074313166432000, PairScoredRow.ofMoment 0x19604 [(0x1, -29300), (0x2, 19207), (0x3, -27992), (0x4, 28202), (0x5, -3045), (0x9, 11405), (0xa, -7476), (0xb, 4019), (0xc, -10977), (0xd, 437), (0x11, 11405), (0x12, -7476), (0x13, 4019), (0x14, -10977), (0x15, 437), (0x20, -1777), (0x22, 48337), (0x28, 692), (0x2a, -6940), (0x30, 692), (0x32, -6940), (0x40, -16332), (0x44, 32919), (0x48, 6357), (0x4c, -4726), (0x50, 6357), (0x54, -4726), (0x60, -50219), (0x68, 7210), (0x70, 7210)]),
    (203927650157268965055744000000000000, PairScoredRow.ofCut 0x19604 0x54 0x100000001000004050500083f0e 0x0),
    (1808970801819950921644800, PairScoredRow.ofMoment 0x19604 [(0x1, -8702), (0x2, -1150), (0x3, -31463), (0x4, -4228), (0x5, -41293), (0x9, 10277), (0xa, 1358), (0xb, -19526), (0xc, 4993), (0xd, -25626), (0x11, 10277), (0x12, 1358), (0x13, -19526), (0x14, 4993), (0x15, -25626), (0x20, 7991), (0x22, 21848), (0x28, -9437), (0x2a, 13559), (0x30, -9437), (0x32, 13559), (0x40, 6089), (0x44, 5943), (0x48, -7191), (0x4c, 3688), (0x50, -7191), (0x54, 3688), (0x60, 44965), (0x68, 27906), (0x70, 27906)]),
    (49166067160898796552998400, PairScoredRow.ofMoment 0x19604 [(0x8, 14948), (0x9, 20337), (0xa, 20337), (0xb, 23275), (0xc, 20337), (0xd, 23275), (0x10, -14948), (0x11, -20337), (0x12, -20337), (0x13, -23275), (0x14, -20337), (0x15, -23275), (0x28, 20337), (0x2a, 23275), (0x30, -20337), (0x32, -23275), (0x48, 20337), (0x4c, 23275), (0x50, -20337), (0x54, -23275), (0x68, 23275), (0x70, -23275)]),
    (126462162210113980789862400, PairScoredRow.ofMoment 0x19604 [(0x8, -31831), (0x9, -16678), (0xa, -16678), (0xb, 22786), (0xc, -16678), (0xd, 22786), (0x10, 31831), (0x11, 16678), (0x12, 16678), (0x13, -22786), (0x14, 16678), (0x15, -22786), (0x28, -16678), (0x2a, 22786), (0x30, 16678), (0x32, -22786), (0x48, -16678), (0x4c, 22786), (0x50, 16678), (0x54, -22786), (0x68, 22786), (0x70, -22786)]),
    (637436387712646169746560000000000000, PairScoredRow.ofCut 0x19604 0x54 0x1000000000000050505000a2f0e 0x0),
    (29125831098245236318656000, PairScoredRow.ofMoment 0x19604 [(0x1, 2872), (0x2, -17203), (0x3, 24662), (0x4, 12556), (0x5, -26550), (0x9, 2861), (0xa, -17138), (0xb, -23456), (0xc, 12510), (0xd, 25251), (0x11, 2861), (0x12, -17138), (0x13, -23456), (0x14, 12510), (0x15, 25251), (0x20, 24963), (0x22, -13355), (0x28, 24870), (0x2a, 12701), (0x30, 24870), (0x32, 12701), (0x40, -23188), (0x44, 18296), (0x48, -23102), (0x4c, -17401), (0x50, -23102), (0x54, -17401), (0x60, -3054), (0x68, 2905), (0x70, 2905)]),
    (50695067932848046732147200, PairScoredRow.ofMoment 0x19604 [(0x1, -440), (0x2, -47451), (0x3, 3252), (0x4, 47179), (0x5, -3174), (0x9, -5), (0xa, -538), (0xb, -16261), (0xc, 535), (0xd, 15870), (0x11, -5), (0x12, -538), (0x13, -16261), (0x14, 535), (0x15, 15870), (0x20, -28886), (0x22, 5184), (0x28, -327), (0x2a, -25920), (0x30, -327), (0x32, -25920), (0x40, 29598), (0x44, -5213), (0x48, 335), (0x4c, 26069), (0x50, 335), (0x54, 26069), (0x60, -48), (0x68, 242), (0x70, 242)]),
    (71014010966876534822496000, PairScoredRow.ofMoment 0x19604 [(0x1, 31029), (0x2, 21793), (0x3, -16863), (0x4, -2616), (0x5, -9071), (0x9, -19796), (0xa, -13903), (0xb, -27959), (0xc, 1669), (0xd, -15039), (0x11, -19796), (0x12, -13903), (0x13, -27959), (0x14, 1669), (0x15, -15039), (0x20, -17561), (0x22, -1351), (0x28, 11203), (0x2a, -2240), (0x30, 11203), (0x32, -2240), (0x40, -32646), (0x44, 11257), (0x48, 20827), (0x4c, 18664), (0x50, 20827), (0x54, 18664), (0x60, 16028), (0x68, 26574), (0x70, 26574)]),
    (4406174148113691586617600, PairScoredRow.ofMoment 0x19604 [(0x0, -66948), (0x1, 6813), (0x2, 6813), (0x3, -6028), (0x4, 6813), (0x5, -6028), (0x8, 44579), (0x9, -6205), (0xa, -6205), (0xb, 8629), (0xc, -6205), (0xd, 8629), (0x10, 44579), (0x11, -6205), (0x12, -6205), (0x13, 8629), (0x14, -6205), (0x15, 8629), (0x20, 6813), (0x22, -6028), (0x28, -6205), (0x2a, 8629), (0x30, -6205), (0x32, 8629), (0x40, 6813), (0x44, -6028), (0x48, -6205), (0x4c, 8629), (0x50, -6205), (0x54, 8629), (0x60, -6028), (0x68, 8629), (0x70, 8629)]),
    (26778357614168324087616000000000000, PairScoredRow.ofCut 0x19604 0x55 0x101000000000004050500001d0d 0x0),
    (72745331297378278497235200, PairScoredRow.ofMoment 0x19604 [(0x9, -13719), (0xa, -39831), (0xb, -16840), (0xc, 31352), (0xd, 5545), (0x11, 13719), (0x12, 39831), (0x13, 16840), (0x14, -31352), (0x15, -5545), (0x28, -10898), (0x2a, -15952), (0x30, 10898), (0x32, 15952), (0x48, 33096), (0x4c, 20267), (0x50, -33096), (0x54, -20267), (0x68, 6980), (0x70, -6980)])
  ]

private theorem checkedRows97 : rows97.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows97 := by
  simp only [rows97, Erdos23Certificate100H9Core.rows97, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup97 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged97 B tags = Erdos23Certificate100H9LargeGroup097.group.evaluate B (degreePrunedRootSource B 7 0x19604) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x19604 rows97).evaluate B (degreePrunedRootSource B 7 0x19604)
  rw [core_pairScore 0x19604 rows97 B _ _ checkedRows97]
  unfold Erdos23Certificate100H9Core.tagged97
  apply core_taggedPairScore_eq B tags valid 0x19604 Erdos23Certificate100H9Core.autos97 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x19604 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK97, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows98 : List (Nat × PairScoredRow 25 7 100 100 0x1960c) := [
    (132425797529395018978560000000000000, PairScoredRow.ofCut 0x1960c 0xd 0x101010011010000050405001e0004 0x0),
    (70521799747042522105920000, PairScoredRow.ofMoment 0x1960c [(0x2, -728), (0x3, -20624), (0x4, 728), (0x5, 20624), (0xa, -14730), (0xc, 14730), (0x12, -6412), (0x13, 6484), (0x14, 6412), (0x15, -6484), (0x20, -10052), (0x22, 1370), (0x28, -5392), (0x2a, -15405), (0x30, 2929), (0x32, -62419), (0x40, 10052), (0x44, -1370), (0x48, 5392), (0x4c, 15405), (0x50, -2929), (0x54, 62419)]),
    (30154471847744390834688000, PairScoredRow.ofMoment 0x1960c [(0x0, -20534), (0x1, 3297), (0x2, 627), (0x3, 12545), (0x4, 627), (0x5, 12545), (0x8, -19758), (0xa, 13483), (0xc, 13483), (0x10, 9148), (0x11, -47710), (0x12, 7781), (0x13, 11645), (0x14, 7781), (0x15, 11645), (0x20, -14744), (0x22, -12497), (0x28, -3437), (0x2a, 9834), (0x30, 4425), (0x32, -12824), (0x40, -14744), (0x44, -12497), (0x48, -3437), (0x4c, 9834), (0x50, 4425), (0x54, -12824), (0x60, -13776), (0x68, 48994), (0x70, -42700)]),
    (309898708565908588023744000, PairScoredRow.ofMoment 0x1960c [(0x0, 22507), (0x1, -38021), (0x2, 92), (0x3, -24337), (0x4, 92), (0x5, -24337), (0x8, 5624), (0xa, 33185), (0xc, 33185), (0x10, -10739), (0x11, -5509), (0x12, 14047), (0x13, -23788), (0x14, 14047), (0x15, -23788), (0x20, -6014), (0x22, 13981), (0x28, -6008), (0x2a, 18394), (0x30, 11102), (0x32, 5672), (0x40, -6014), (0x44, 13981), (0x48, -6008), (0x4c, 18394), (0x50, 11102), (0x54, 5672), (0x60, -5221), (0x68, 24309), (0x70, -28563)]),
    (1063201573775902023872640000000000000, PairScoredRow.ofCut 0x1960c 0x33 0x100001111110000000000101531 0x0),
    (72073879797467958379200000, PairScoredRow.ofMoment 0x1960c [(0x0, 8463), (0x1, 5148), (0x2, 1777), (0x3, 20062), (0x4, 1777), (0x5, 20062), (0x8, -22132), (0xa, 22529), (0xc, 22529), (0x10, 4979), (0x11, 15750), (0x12, -17982), (0x13, 11667), (0x14, -17982), (0x15, 11667), (0x20, -13485), (0x22, -28061), (0x28, 9827), (0x2a, 11279), (0x30, 8495), (0x32, -18736), (0x40, -13485), (0x44, -28061), (0x48, 9827), (0x4c, 11279), (0x50, 8495), (0x54, -18736), (0x60, 8440), (0x68, -47406), (0x70, -29031)]),
    (292109674280563746351360000000000000, PairScoredRow.ofCut 0x1960c 0x6a 0x10001000000000003b103f 0x0),
    (72756058404218713413120000, PairScoredRow.ofMoment 0x1960c [(0x2, -9510), (0x3, 38445), (0x4, 9510), (0x5, -38445), (0xa, 617), (0xc, -617), (0x12, 6038), (0x13, -39182), (0x14, -6038), (0x15, 39182), (0x20, -11634), (0x22, 15708), (0x28, -24772), (0x2a, -24410), (0x30, 7452), (0x32, 14572), (0x40, 11634), (0x44, -15708), (0x48, 24772), (0x4c, 24410), (0x50, -7452), (0x54, -14572)]),
    (145554920437678078440960000000000000, PairScoredRow.ofCut 0x1960c 0x70 0x1000000004000028153e 0x0),
    (193443298899610136065920000000000000, PairScoredRow.ofCut 0x1960c 0x6c 0x1000000040000003f042f 0x0),
    (51958433571536379134016000, PairScoredRow.ofMoment 0x1960c [(0x0, 46866), (0x1, 2849), (0x2, -6766), (0x3, 1681), (0x4, -6766), (0x5, 1681), (0x8, 1307), (0xa, -7956), (0xc, -7956), (0x10, -6337), (0x11, -18809), (0x12, 6514), (0x13, -2323), (0x14, 6514), (0x15, -2323), (0x20, -4698), (0x22, 6266), (0x28, -3916), (0x2a, 37644), (0x30, 12167), (0x32, -42089), (0x40, -4698), (0x44, 6266), (0x48, -3916), (0x4c, 37644), (0x50, 12167), (0x54, -42089), (0x60, 492), (0x68, -10399), (0x70, 12064)]),
    (285243327189684576599040000000000000, PairScoredRow.ofCut 0x1960c 0x3 0x10101001111100005050000341000 0x0)
  ]

private theorem checkedRows98 : rows98.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows98 := by
  simp only [rows98, Erdos23Certificate100H9Core.rows98, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup98 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged98 B tags = Erdos23Certificate100H9LargeGroup098.group.evaluate B (degreePrunedRootSource B 7 0x1960c) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x1960c rows98).evaluate B (degreePrunedRootSource B 7 0x1960c)
  rw [core_pairScore 0x1960c rows98 B _ _ checkedRows98]
  unfold Erdos23Certificate100H9Core.tagged98
  apply core_taggedPairScore_eq B tags valid 0x1960c Erdos23Certificate100H9Core.autos98 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x1960c (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK98, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows99 : List (Nat × PairScoredRow 25 7 100 100 0x19654) := [
    (48694869523376827027200000000000000, PairScoredRow.ofUpper 0x19654),
    (30464215569546546332160000000000000, PairScoredRow.ofCut 0x19654 0x2b 0x10001001111110000000000150031 0x0),
    (175059161766353588480064000, PairScoredRow.ofMoment 0x19654 [(0x1, -38065), (0x2, 38065), (0x4, -15172), (0x5, -31130), (0x8, -15172), (0x9, -31130), (0xc, -1309), (0xd, -33577), (0x10, 15172), (0x12, 31130), (0x20, 15172), (0x22, 31130), (0x30, 1309), (0x32, 33577), (0x44, 2790), (0x48, 2790), (0x4c, -2794), (0x50, -2790), (0x60, -2790), (0x70, 2794)]),
    (380620641826597179490560000000000000, PairScoredRow.ofCut 0x19654 0x54 0x10000000000000401050000230e 0x0),
    (176721746928648639822720000000000000, PairScoredRow.ofCut 0x19654 0x7c 0x1000000050004023f 0x0),
    (44327885923149720978240000000000000, PairScoredRow.ofCut 0x19654 0x54 0x10100000000000501050000230a 0x0)
  ]

private theorem checkedRows99 : rows99.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows99 := by
  simp only [rows99, Erdos23Certificate100H9Core.rows99, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup99 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged99 B tags = Erdos23Certificate100H9LargeGroup099.group.evaluate B (degreePrunedRootSource B 7 0x19654) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x19654 rows99).evaluate B (degreePrunedRootSource B 7 0x19654)
  rw [core_pairScore 0x19654 rows99 B _ _ checkedRows99]
  unfold Erdos23Certificate100H9Core.tagged99
  apply core_taggedPairScore_eq B tags valid 0x19654 Erdos23Certificate100H9Core.autos99 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x19654 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK99, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

end Erdos23Certificate100H9
