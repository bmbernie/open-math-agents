import Erdos23Certificate100H9CorePart100
import FlagReplayCorePair
import FlagReplayCoreTagModels
import Erdos23Certificate100H9LargePart100

namespace Erdos23Certificate100H9
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def rows100 : List (Nat × PairScoredRow 25 7 100 100 0x196a0) := [
    (171707694700299079202496000, PairScoredRow.ofMoment 0x196a0 [(0x1, -8832), (0x2, 7958), (0x3, -564), (0x4, 7958), (0x5, -564), (0x6, 52634), (0x7, 1524), (0x8, -5507), (0x9, -47422), (0xa, 1580), (0xb, -1373), (0x10, -5507), (0x11, -47422), (0x14, 1580), (0x15, -1373), (0x20, 1965), (0x22, 32817), (0x28, -2283), (0x2a, 950), (0x30, -11712), (0x40, 1965), (0x44, 32817), (0x48, -11712), (0x50, -2283), (0x54, 950), (0x60, 2534), (0x68, -339), (0x70, -339)]),
    (52264599872414560690752000, PairScoredRow.ofMoment 0x196a0 [(0x1, -5578), (0x2, -937), (0x3, 1161), (0x4, -6019), (0x5, 2067), (0x6, -36175), (0x7, -28106), (0x8, 4410), (0x9, -6074), (0xa, -619), (0xb, -4719), (0x10, -1928), (0x11, -39035), (0x14, 1416), (0x15, -30329), (0x20, 6436), (0x22, 28601), (0x28, -1933), (0x2a, 22222), (0x30, 23446), (0x40, 3615), (0x44, -12502), (0x48, 41738), (0x50, -301), (0x54, -9713), (0x60, -1792), (0x68, 32429), (0x70, 18217)]),
    (43228769075702090496000000000000000, PairScoredRow.ofCut 0x196a0 0x68 0x1100000001000400330cfe 0x1),
    (31220956592396692273152000, PairScoredRow.ofMoment 0x196a0 [(0x1, -5970), (0x2, 1283), (0x3, 5369), (0x4, 1374), (0x5, 5265), (0x6, -52359), (0x7, 2675), (0x8, 5399), (0x9, 11255), (0xa, -7654), (0xb, -575), (0x10, 5358), (0x11, 12047), (0x14, -7712), (0x15, -615), (0x20, -3686), (0x22, 47350), (0x28, -1962), (0x2a, -2419), (0x30, -32963), (0x40, -3758), (0x44, 46997), (0x48, -32327), (0x50, -1833), (0x54, -2401), (0x60, 8528), (0x68, 1651), (0x70, 1684)]),
    (15959135113876949258880000000000000, PairScoredRow.ofCut 0x196a0 0x4f 0x10001000100000001010500130001 0x0),
    (126142459581088760040000000, PairScoredRow.ofMoment 0x196a0 [(0x1, 3328), (0x2, -13184), (0x3, -1948), (0x4, 11703), (0x5, 2971), (0x6, -8986), (0x7, 9456), (0x8, 2539), (0x9, 35595), (0xa, -2104), (0xb, -37458), (0x10, -8537), (0x11, -31596), (0x14, 626), (0x15, 33249), (0x20, 12054), (0x22, -6856), (0x28, 2884), (0x2a, 7214), (0x30, 21339), (0x40, -7904), (0x44, 23047), (0x48, -32544), (0x50, -3249), (0x54, -24253), (0x60, 820), (0x68, 34247), (0x70, -22456)]),
    (74875397802515104975488000, PairScoredRow.ofMoment 0x196a0 [(0x1, -8317), (0x2, 7475), (0x3, -2111), (0x4, 7512), (0x5, -2019), (0x6, 37890), (0x7, 35583), (0x8, -5153), (0x9, -34054), (0xa, 5823), (0xb, -31981), (0x10, -5219), (0x11, -34221), (0x14, 5750), (0x15, -32137), (0x20, 1810), (0x22, 23474), (0x28, -8382), (0x2a, 22045), (0x30, -8618), (0x40, 1892), (0x44, 23774), (0x48, -8244), (0x50, -8341), (0x54, 22326), (0x60, 9280), (0x68, -7742), (0x70, -8093)]),
    (292866230946759724324224000, PairScoredRow.ofMoment 0x196a0 [(0x3, 13339), (0x5, 6807), (0x6, 42236), (0x7, 7557), (0x9, 48566), (0xa, 9826), (0xb, 8689), (0x11, 4102), (0x14, -4851), (0x15, 734), (0x22, 18325), (0x28, -1086), (0x2a, 3279), (0x30, -50391), (0x44, -37122), (0x48, -25716), (0x50, -12856), (0x54, -6642), (0x60, -11180), (0x68, -4601), (0x70, -9016)]),
    (409632752564001835102080000000000000, PairScoredRow.ofCut 0x196a0 0xf 0x10101001100010001010500130001 0x0)
  ]

private theorem checkedRows100 : rows100.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows100 := by
  simp only [rows100, Erdos23Certificate100H9Core.rows100, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup100 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged100 B tags = Erdos23Certificate100H9LargeGroup100.group.evaluate B (degreePrunedRootSource B 7 0x196a0) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x196a0 rows100).evaluate B (degreePrunedRootSource B 7 0x196a0)
  rw [core_pairScore 0x196a0 rows100 B _ _ checkedRows100]
  unfold Erdos23Certificate100H9Core.tagged100
  apply core_taggedPairScore_eq B tags valid 0x196a0 Erdos23Certificate100H9Core.autos100 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x196a0 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK100, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows101 : List (Nat × PairScoredRow 25 7 100 100 0x196a8) := [
    (401026773404495876520960000000000000, PairScoredRow.ofUpper 0x196a8),
    (146139754543386814425600000, PairScoredRow.ofMoment 0x196a8 [(0x1, -12875), (0x3, 15186), (0x4, -8151), (0x5, 732), (0x6, 16685), (0x7, -35441), (0x8, 12875), (0xa, -15186), (0x10, 8566), (0x11, 3542), (0x14, -2271), (0x15, 26646), (0x20, 8151), (0x22, -16685), (0x28, -732), (0x2a, 35441), (0x30, 39589), (0x40, -8566), (0x44, -39589), (0x48, -3542), (0x54, -25174), (0x60, 2271), (0x68, -26646), (0x70, 25174)]),
    (625715921954418860759040000000000000, PairScoredRow.ofCut 0x196a8 0x15 0x10101000001110000050500000544 0x0),
    (148659357905038422554112000, PairScoredRow.ofMoment 0x196a8 [(0x1, 3596), (0x3, -13922), (0x4, -11122), (0x5, 32452), (0x6, -4810), (0x7, -34649), (0x8, -3596), (0xa, 13922), (0x10, 27148), (0x11, 18444), (0x14, -2345), (0x15, 35491), (0x20, 11122), (0x22, 4810), (0x28, -32452), (0x2a, 34649), (0x30, 4998), (0x40, -27148), (0x44, -4998), (0x48, -18444), (0x54, -5039), (0x60, 2345), (0x68, -35491), (0x70, 5039)]),
    (14673543103359526700160000000000000, PairScoredRow.ofCut 0x196a8 0x74 0x10000000500000205af 0x0),
    (62972175430415768799744000, PairScoredRow.ofMoment 0x196a8 [(0x1, -32469), (0x3, -34363), (0x4, -8954), (0x5, 14949), (0x6, 16680), (0x7, -43669), (0x8, 32469), (0xa, 34363), (0x10, 4093), (0x11, -11081), (0x14, -4972), (0x15, -4932), (0x20, 8954), (0x22, -16680), (0x28, -14949), (0x2a, 43669), (0x30, -7321), (0x40, -4093), (0x44, 7321), (0x48, 11081), (0x54, -5826), (0x60, 4972), (0x68, 4932), (0x70, 5826)]),
    (743183940763100825936640000000000000, PairScoredRow.ofCut 0x196a8 0x2b 0x10001001101110000000000310071 0x0),
    (77571178092194988269376000, PairScoredRow.ofMoment 0x196a8 [(0x1, 18403), (0x3, -8682), (0x4, 18595), (0x5, 2861), (0x6, -11326), (0x7, -42318), (0x8, -18403), (0xa, 8682), (0x10, -4346), (0x11, -21207), (0x14, -10690), (0x15, 40054), (0x20, -18595), (0x22, 11326), (0x28, -2861), (0x2a, 42318), (0x30, -9329), (0x40, 4346), (0x44, 9329), (0x48, 21207), (0x54, 6213), (0x60, 10690), (0x68, -40054), (0x70, -6213)]),
    (86075957422569094795584000, PairScoredRow.ofMoment 0x196a8 [(0x0, -6141), (0x1, 1736), (0x2, 4134), (0x3, 14028), (0x4, -1230), (0x5, -1898), (0x6, -40319), (0x7, 5087), (0x8, 1736), (0xa, 14028), (0x10, 15730), (0x11, 43141), (0x14, -5468), (0x15, -23773), (0x20, -1230), (0x22, -40319), (0x28, -1898), (0x2a, 5087), (0x30, -12567), (0x40, 15730), (0x44, -12567), (0x48, 43141), (0x50, -22176), (0x54, 2957), (0x60, -5468), (0x68, -23773), (0x70, 2957)]),
    (17944536137460080125824000, PairScoredRow.ofMoment 0x196a8 [(0x1, -19138), (0x3, -3676), (0x4, 3032), (0x5, 8262), (0x6, 14100), (0x7, -26604), (0x8, 19138), (0xa, 3676), (0x10, -1723), (0x11, -2263), (0x14, 2809), (0x15, 43512), (0x20, -3032), (0x22, -14100), (0x28, -8262), (0x2a, 26604), (0x30, -34763), (0x40, 1723), (0x44, 34763), (0x48, 2263), (0x54, -22770), (0x60, -2809), (0x68, -43512), (0x70, 22770)]),
    (79146715768262636376960000000000000, PairScoredRow.ofCut 0x196a8 0x2b 0x10101001101110000000000310071 0x0),
    (11645993320655249312064000, PairScoredRow.ofMoment 0x196a8 [(0x1, 694), (0x3, -2244), (0x4, 14670), (0x5, 24770), (0x6, -4300), (0x7, -39578), (0x8, -694), (0xa, 2244), (0x10, -12403), (0x11, -13300), (0x14, -5441), (0x15, 3880), (0x20, -14670), (0x22, 4300), (0x28, -24770), (0x2a, 39578), (0x30, 31401), (0x40, 12403), (0x44, -31401), (0x48, 13300), (0x54, -34920), (0x60, 5441), (0x68, -3880), (0x70, 34920)])
  ]

private theorem checkedRows101 : rows101.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows101 := by
  simp only [rows101, Erdos23Certificate100H9Core.rows101, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup101 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged101 B tags = Erdos23Certificate100H9LargeGroup101.group.evaluate B (degreePrunedRootSource B 7 0x196a8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x196a8 rows101).evaluate B (degreePrunedRootSource B 7 0x196a8)
  rw [core_pairScore 0x196a8 rows101 B _ _ checkedRows101]
  unfold Erdos23Certificate100H9Core.tagged101
  apply core_taggedPairScore_eq B tags valid 0x196a8 Erdos23Certificate100H9Core.autos101 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x196a8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK101, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows102 : List (Nat × PairScoredRow 25 7 100 100 0x196ac) := [
    (207686655750329251372800000000000000, PairScoredRow.ofUpper 0x196ac),
    (302199434097336819267840000000000000, PairScoredRow.ofCut 0x196ac 0x33 0x100001001110000010000100531 0x0),
    (14146304790651876190656000, PairScoredRow.ofMoment 0x196ac [(0x0, -26754), (0x1, -27717), (0x2, -27717), (0x3, -18351), (0x4, -30396), (0x5, -11534), (0x8, -30396), (0xa, -11534), (0x10, -28061), (0x11, 1241), (0x14, 404), (0x15, 18566), (0x20, -28061), (0x22, 1241), (0x28, 404), (0x2a, 18566), (0x30, -6398), (0x40, -1198), (0x44, 6835), (0x48, 6835), (0x50, 2086), (0x54, 11932), (0x60, 2086), (0x68, 11932), (0x70, 50992)]),
    (9020494698060726264384000, PairScoredRow.ofMoment 0x196ac [(0x0, 9010), (0x1, -5476), (0x2, -5476), (0x3, -5971), (0x4, 17985), (0x5, 19261), (0x8, 17985), (0xa, 19261), (0x10, 1727), (0x11, 23269), (0x14, 12150), (0x15, -11996), (0x20, 1727), (0x22, 23269), (0x28, 12150), (0x2a, -11996), (0x30, 39858), (0x40, -11061), (0x44, -39930), (0x48, -39930), (0x50, -9135), (0x54, 14144), (0x60, -9135), (0x68, 14144), (0x70, -35994)]),
    (21526801522667408499840000, PairScoredRow.ofMoment 0x196ac [(0x0, 40419), (0x1, 13428), (0x2, 13428), (0x3, 24543), (0x4, -95), (0x5, 18080), (0x8, -95), (0xa, 18080), (0x10, -4062), (0x11, 20847), (0x14, -5463), (0x15, -27363), (0x20, -4062), (0x22, 20847), (0x28, -5463), (0x2a, -27363), (0x30, -43981), (0x40, 28903), (0x44, 13247), (0x48, 13247), (0x50, 3118), (0x54, -7570), (0x60, 3118), (0x68, -7570), (0x70, -32178)]),
    (353638330084224361205568000, PairScoredRow.ofMoment 0x196ac [(0x0, -38630), (0x1, -8982), (0x2, -8982), (0x3, 7873), (0x4, -26232), (0x5, -12405), (0x8, -26232), (0xa, -12405), (0x10, -30461), (0x11, -18973), (0x14, -15407), (0x15, 14517), (0x20, -30461), (0x22, -18973), (0x28, -15407), (0x2a, 14517), (0x30, -4399), (0x40, -16599), (0x44, 8278), (0x48, 8278), (0x50, 25564), (0x54, 12113), (0x60, 25564), (0x68, 12113), (0x70, 33107)]),
    (23036171129795825616384000, PairScoredRow.ofMoment 0x196ac [(0x1, -15198), (0x2, 15198), (0x4, 27506), (0x5, 30360), (0x8, -27506), (0xa, -30360), (0x10, -11813), (0x11, -2725), (0x14, 27772), (0x15, 16478), (0x20, 11813), (0x22, 2725), (0x28, -27772), (0x2a, -16478), (0x44, 26270), (0x48, -26270), (0x50, -10711), (0x54, 33107), (0x60, 10711), (0x68, -33107)])
  ]

private theorem checkedRows102 : rows102.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows102 := by
  simp only [rows102, Erdos23Certificate100H9Core.rows102, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup102 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged102 B tags = Erdos23Certificate100H9LargeGroup102.group.evaluate B (degreePrunedRootSource B 7 0x196ac) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x196ac rows102).evaluate B (degreePrunedRootSource B 7 0x196ac)
  rw [core_pairScore 0x196ac rows102 B _ _ checkedRows102]
  unfold Erdos23Certificate100H9Core.tagged102
  apply core_taggedPairScore_eq B tags valid 0x196ac Erdos23Certificate100H9Core.autos102 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x196ac (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK102, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows103 : List (Nat × PairScoredRow 25 7 100 100 0x19df8) := [
    (18962860250687351910912000, PairScoredRow.ofMoment 0x19df8 [(0x0, -5802), (0x1, -21698), (0x2, -21698), (0x3, -32620), (0x4, -8380), (0x5, -11876), (0x6, -11876), (0x7, -37150), (0x8, -402), (0x10, -402), (0x18, 16120), (0x20, -402), (0x28, 16120), (0x30, 16120), (0x38, -32414), (0x40, 13969), (0x44, 46280), (0x48, -176), (0x50, -176), (0x58, 916), (0x60, -176), (0x68, 916), (0x70, 916), (0x78, 45365)]),
    (9453309401185867842240000, PairScoredRow.ofMoment 0x19df8 [(0x0, -17974), (0x1, -9875), (0x2, -9875), (0x3, -21302), (0x4, 7982), (0x5, 5725), (0x6, 5725), (0x7, 54811), (0x8, -28330), (0x10, -28330), (0x18, -9449), (0x20, -28330), (0x28, -9449), (0x30, -9449), (0x38, 12748), (0x40, -15262), (0x44, 14819), (0x48, 5448), (0x50, 5448), (0x58, 23648), (0x60, 5448), (0x68, 23648), (0x70, 23648), (0x78, 28936)]),
    (1391263961567806300128000, PairScoredRow.ofMoment 0x19df8 [(0x0, 6406), (0x1, -8546), (0x2, -8546), (0x3, -38016), (0x4, 18264), (0x5, 7955), (0x6, 7955), (0x7, -49143), (0x8, 26045), (0x10, 26045), (0x18, -4629), (0x20, 26045), (0x28, -4629), (0x30, -4629), (0x38, 47287), (0x40, -9603), (0x44, 8893), (0x48, 11032), (0x50, 11032), (0x58, -12044), (0x60, 11032), (0x68, -12044), (0x70, -12044), (0x78, 13621)]),
    (5978393894344917194688000, PairScoredRow.ofMoment 0x19df8 [(0x0, 19843), (0x1, -3767), (0x2, -3767), (0x3, -26102), (0x4, 12987), (0x5, 9781), (0x6, 9781), (0x7, 33001), (0x8, 4488), (0x10, 4488), (0x18, -21815), (0x20, 4488), (0x28, -21815), (0x30, -21815), (0x38, -46000), (0x40, 18305), (0x44, 38625), (0x48, 9589), (0x50, 9589), (0x58, -16723), (0x60, 9589), (0x68, -16723), (0x70, -16723), (0x78, 30026)]),
    (13912648819228051392192000, PairScoredRow.ofMoment 0x19df8 [(0x0, 49758), (0x1, 34268), (0x2, 34268), (0x3, -3653), (0x4, 32171), (0x5, -23144), (0x6, -23144), (0x7, 8543), (0x8, 4453), (0x10, 4453), (0x18, 15641), (0x20, 4453), (0x28, 15641), (0x30, 15641), (0x38, -14928), (0x40, 9191), (0x44, -17198), (0x48, -19814), (0x50, -19814), (0x58, -10562), (0x60, -19814), (0x68, -10562), (0x70, -10562), (0x78, -8606)]),
    (21664662150013815247392000, PairScoredRow.ofMoment 0x19df8 [(0x0, 35090), (0x1, -11007), (0x2, -11007), (0x3, -52347), (0x4, 41751), (0x5, 13340), (0x6, 13340), (0x7, 21359), (0x8, 6950), (0x10, 6950), (0x18, -14508), (0x20, 6950), (0x28, -14508), (0x30, -14508), (0x38, 31575), (0x40, 1192), (0x44, 28152), (0x48, 5066), (0x50, 5066), (0x58, -11087), (0x60, 5066), (0x68, -11087), (0x70, -11087), (0x78, -14764)]),
    (27264819679305211139136000, PairScoredRow.ofMoment 0x19df8 [(0x0, -525), (0x1, -19809), (0x2, -19809), (0x3, 5761), (0x4, -5270), (0x5, 1628), (0x6, 1628), (0x7, -45502), (0x8, 19816), (0x10, 19816), (0x18, 22750), (0x20, 19816), (0x28, 22750), (0x30, 22750), (0x38, -32340), (0x40, -12384), (0x44, 8454), (0x48, -23797), (0x50, -23797), (0x58, -15132), (0x60, -23797), (0x68, -15132), (0x70, -15132), (0x78, 26286)]),
    (53682564529790628772032000, PairScoredRow.ofMoment 0x19df8 [(0x0, 426), (0x1, 5023), (0x2, 5023), (0x3, -17286), (0x4, -956), (0x5, -29150), (0x6, -29150), (0x7, 6055), (0x8, -15036), (0x10, -15036), (0x18, -3453), (0x20, -15036), (0x28, -3453), (0x30, -3453), (0x38, -52051), (0x40, 39339), (0x44, 40267), (0x48, 8540), (0x50, 8540), (0x58, 19168), (0x60, 8540), (0x68, 19168), (0x70, 19168), (0x78, 370)])
  ]

private theorem checkedRows103 : rows103.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows103 := by
  simp only [rows103, Erdos23Certificate100H9Core.rows103, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup103 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged103 B tags = Erdos23Certificate100H9LargeGroup103.group.evaluate B (degreePrunedRootSource B 7 0x19df8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x19df8 rows103).evaluate B (degreePrunedRootSource B 7 0x19df8)
  rw [core_pairScore 0x19df8 rows103 B _ _ checkedRows103]
  unfold Erdos23Certificate100H9Core.tagged103
  apply core_taggedPairScore_eq B tags valid 0x19df8 Erdos23Certificate100H9Core.autos103 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x19df8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK103, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows104 : List (Nat × PairScoredRow 25 7 100 100 0x19ee0) := [
    (2876635288514353766400000000000000, PairScoredRow.ofUpper 0x19ee0),
    (68333187746372704337952000, PairScoredRow.ofMoment 0x19ee0 [(0x4, 4164), (0x5, -14043), (0x6, -14043), (0x7, 19808), (0x8, -4164), (0x9, 14043), (0xa, 14043), (0xb, -19808), (0x10, 36167), (0x14, 22060), (0x20, -36167), (0x28, -22060), (0x44, -46723), (0x48, 46723), (0x50, 5679), (0x54, 13634), (0x60, -5679), (0x68, -13634)]),
    (197075492845020780661440000000000000, PairScoredRow.ofCut 0x19ee0 0x7 0x10101001101010001010100010700 0x0),
    (71697442527848663285760000000000000, PairScoredRow.ofCut 0x19ee0 0x30 0x100001001110000000000000ff0 0x0),
    (83555950424076105921792000, PairScoredRow.ofMoment 0x19ee0 [(0x0, 33786), (0x1, 2705), (0x2, 2705), (0x3, 21347), (0x4, -8092), (0x5, 22480), (0x6, 22480), (0x7, 6374), (0x8, -8092), (0x9, 22480), (0xa, 22480), (0xb, 6374), (0x10, -11029), (0x14, -2748), (0x20, -11029), (0x28, -2748), (0x30, -49021), (0x40, 2651), (0x44, 34393), (0x48, 34393), (0x50, -6259), (0x54, -20262), (0x60, -6259), (0x68, -20262), (0x70, -14865)]),
    (128554641242509901614272000, PairScoredRow.ofMoment 0x19ee0 [(0x4, 2706), (0x5, 24970), (0x6, 24970), (0x7, -26916), (0x8, -2706), (0x9, -24970), (0xa, -24970), (0xb, 26916), (0x10, -25911), (0x14, -27544), (0x20, 25911), (0x28, 27544), (0x44, -5519), (0x48, 5519), (0x50, -33473), (0x54, -20983), (0x60, 33473), (0x68, 20983)]),
    (32872280871495690535680000000000000, PairScoredRow.ofCut 0x19ee0 0x7 0x10101001101010001010100010000 0x0),
    (55080611595961436602656000, PairScoredRow.ofMoment 0x19ee0 [(0x0, -46538), (0x1, -21064), (0x2, -21064), (0x3, -20415), (0x4, -2907), (0x5, -17295), (0x6, -17295), (0x7, -8961), (0x8, -2907), (0x9, -17295), (0xa, -17295), (0xb, -8961), (0x10, 14502), (0x14, 1029), (0x20, 14502), (0x28, 1029), (0x30, 18243), (0x40, -1071), (0x44, -2723), (0x48, -2723), (0x50, -17273), (0x54, 19816), (0x60, -17273), (0x68, 19816), (0x70, 54794)]),
    (1993762297115967492576000, PairScoredRow.ofMoment 0x19ee0 [(0x4, -11405), (0x5, 4016), (0x6, 4016), (0x7, -11045), (0x8, 11405), (0x9, -4016), (0xa, -4016), (0xb, 11045), (0x10, 39755), (0x14, 33305), (0x20, -39755), (0x28, -33305), (0x44, -19945), (0x48, 19945), (0x50, 24981), (0x54, 31688), (0x60, -24981), (0x68, -31688)])
  ]

private theorem checkedRows104 : rows104.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows104 := by
  simp only [rows104, Erdos23Certificate100H9Core.rows104, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup104 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged104 B tags = Erdos23Certificate100H9LargeGroup104.group.evaluate B (degreePrunedRootSource B 7 0x19ee0) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x19ee0 rows104).evaluate B (degreePrunedRootSource B 7 0x19ee0)
  rw [core_pairScore 0x19ee0 rows104 B _ _ checkedRows104]
  unfold Erdos23Certificate100H9Core.tagged104
  apply core_taggedPairScore_eq B tags valid 0x19ee0 Erdos23Certificate100H9Core.autos104 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x19ee0 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK104, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows105 : List (Nat × PairScoredRow 25 7 100 100 0x39df8) := [
    (71949272199169405582080000000000000, PairScoredRow.ofUpper 0x39df8),
    (19039880503441800525600000000000000, PairScoredRow.ofCut 0x39df8 0x78 0x101fe 0x0),
    (7862868758863816014240000000000000, PairScoredRow.ofCut 0x39df8 0x78 0xff 0x0),
    (1913090162821007033248000, PairScoredRow.ofMoment 0x39df8 [(0x0, -28945), (0x1, 30440), (0x2, 30440), (0x3, -20143), (0x4, 30440), (0x5, -20143), (0x6, -20143), (0x7, 34610), (0x8, -24568), (0x10, -24568), (0x18, -2194), (0x20, -24568), (0x28, -2194), (0x30, -2194), (0x38, 19034), (0x40, -24568), (0x48, -2194), (0x50, -2194), (0x58, 19034), (0x60, -2194), (0x68, 19034), (0x70, 19034), (0x78, -8649)]),
    (52174287055575882434160000000000000, PairScoredRow.ofCut 0x39df8 0x68 0x10100000101000001010000010100e8 0x0),
    (4085256001604511389040000000000000, PairScoredRow.ofCut 0x39df8 0x78 0x100000001000101fe 0x0),
    (476743749777995895888000, PairScoredRow.ofMoment 0x39df8 [(0x0, 31331), (0x1, 1499), (0x2, 1499), (0x3, -38833), (0x4, 1499), (0x5, -38833), (0x6, -38833), (0x7, -23938), (0x8, 995), (0x10, 995), (0x18, 25499), (0x20, 995), (0x28, 25499), (0x30, 25499), (0x38, -1296), (0x40, 995), (0x48, 25499), (0x50, 25499), (0x58, -1296), (0x60, 25499), (0x68, -1296), (0x70, -1296), (0x78, 1683)]),
    (2184104012901114750600000, PairScoredRow.ofMoment 0x39df8 [(0x0, 10426), (0x1, 23579), (0x2, 23579), (0x3, -13080), (0x4, 23579), (0x5, -13080), (0x6, -13080), (0x7, -534), (0x8, 28262), (0x10, 28262), (0x18, -4234), (0x20, 28262), (0x28, -4234), (0x30, -4234), (0x38, -27577), (0x40, 28262), (0x48, -4234), (0x50, -4234), (0x58, -27577), (0x60, -4234), (0x68, -27577), (0x70, -27577), (0x78, -36950)])
  ]

private theorem checkedRows105 : rows105.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows105 := by
  simp only [rows105, Erdos23Certificate100H9Core.rows105, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup105 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged105 B tags = Erdos23Certificate100H9LargeGroup105.group.evaluate B (degreePrunedRootSource B 7 0x39df8) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x39df8 rows105).evaluate B (degreePrunedRootSource B 7 0x39df8)
  rw [core_pairScore 0x39df8 rows105 B _ _ checkedRows105]
  unfold Erdos23Certificate100H9Core.tagged105
  apply core_taggedPairScore_eq B tags valid 0x39df8 Erdos23Certificate100H9Core.autos105 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x39df8 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK105, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

private def rows106 : List (Nat × PairScoredRow 25 7 100 100 0x39e70) := [
    (96831355560230304034560000000000000, PairScoredRow.ofLower 0x39e70),
    (1619750590911079382448000, PairScoredRow.ofMoment 0x39e70 [(0x0, 34397), (0x1, 14523), (0x2, -24648), (0x3, -3998), (0x4, -24648), (0x5, -3998), (0x6, -17113), (0x7, -3044), (0x8, 14523), (0x9, 44550), (0x10, 12604), (0x12, 21046), (0x14, 21046), (0x16, -26283), (0x20, -24648), (0x28, -3998), (0x30, 21046), (0x40, -24648), (0x48, -3998), (0x50, 21046), (0x60, -17113), (0x68, -3044), (0x70, -26283)])
  ]

private theorem checkedRows106 : rows106.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) =
    Erdos23Certificate100H9Core.rows106 := by
  simp only [rows106, Erdos23Certificate100H9Core.rows106, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_lowerPair, core_upperPair] <;> rfl

theorem taggedGroup106 (B : AdjMatrix 9) (tags : List (Erd23Core.RootTag 9))
    (valid : Erd23Core.checkFootprintTags B 7 tags = true)
    (recognized : Erd23Core.checkTagLabels Erdos23Certificate100H9Core.models tags = true) :
    Erdos23Certificate100H9Core.tagged106 B tags = Erdos23Certificate100H9LargeGroup106.group.evaluate B (degreePrunedRootSource B 7 0x39e70) := by
  change _ = (EvaluatedRootGroup.prunedPair 0x39e70 rows106).evaluate B (degreePrunedRootSource B 7 0x39e70)
  rw [core_pairScore 0x39e70 rows106 B _ _ checkedRows106]
  unfold Erdos23Certificate100H9Core.tagged106
  apply core_taggedPairScore_eq B tags valid 0x39e70 Erdos23Certificate100H9Core.autos106 _
    (tag_model_separated Erdos23Certificate100H9Core.models Erdos23Certificate100H9Core.separated tags recognized 0x39e70 (by decide +kernel))
  rw [Erdos23Certificate100H9Core.autoOK106, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

end Erdos23Certificate100H9
