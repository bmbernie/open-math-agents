import Erdos23Certificate89H8Score
import Erdos23Certificate89H8CoreData
import FlagReplayCorePair

namespace Erdos23Certificate89H8
open Erdos23Enumeration Erdos23RegularEight
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

theorem coreGroup1 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group1.group.evaluate B (degreePrunedRootSource B 4 0xc) = Erdos23Certificate89H8Core.g1 B := by
  have autosOK : Erdos23Certificate89H8Core.autos1 = compactRootLists (matrix 4 0xc) 4 (matrix 4 0xc) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group1.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos1 autosOK

private def semanticRows2 : List (ℕ × PairScoredRow 25 6 89 89 0x0) := [
    (381504331935342000000000000, PairScoredRow.ofCut 0x0 0x3f 0x100010117 0x0)
  ]

private theorem rowsOK2 : semanticRows2.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData2 := by
  simp only [semanticRows2, Erdos23Certificate89H8Core.pairData2, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup2 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group2.group.evaluate B (degreePrunedRootSource B 6 0x0) = Erdos23Certificate89H8Core.g2 B := by
  change (EvaluatedRootGroup.prunedPair 0x0 semanticRows2).evaluate B
    (degreePrunedRootSource B 6 0x0) = _
  exact core_pairScore 0x0 semanticRows2 B _ _ rowsOK2

private def semanticRows3 : List (ℕ × PairScoredRow 25 6 89 89 0x4a0) := [
    (121672143899460000000000000, PairScoredRow.ofCut 0x4a0 0x0 0x111055403320ee8 0x0),
    (269329544661870000000000000, PairScoredRow.ofCut 0x4a0 0x3f 0x11100000333 0x0),
    (430743846116430000000000000, PairScoredRow.ofCut 0x4a0 0x11 0x110055500000dd4 0x0),
    (4127070207645000000000000, PairScoredRow.ofCut 0x4a0 0x3f 0x10117 0x0),
    (90786568074048000, PairScoredRow.ofMoment 0x4a0 [(0x3, -6112), (0x5, 48743), (0x6, 8511), (0x7, 2748), (0x9, -48743), (0xa, -8511), (0xb, -3405), (0x11, 6112), (0x14, -8511), (0x15, 2491), (0x18, 8511), (0x19, -1834), (0x22, 6112), (0x24, -48743), (0x26, -1834), (0x28, 48743), (0x2a, 2491), (0x30, -6112), (0x34, -3405), (0x38, 2748)]),
    (155265064231662000, PairScoredRow.ofMoment 0x4a0 [(0x3, 22783), (0x5, -8428), (0x6, 43088), (0x7, -6000), (0x9, 8428), (0xa, -43088), (0xb, 1241), (0x11, -22783), (0x14, -43088), (0x15, 7760), (0x18, 43088), (0x19, -3001), (0x22, -22783), (0x24, 8428), (0x26, -3001), (0x28, -8428), (0x2a, 7760), (0x30, 22783), (0x34, 1241), (0x38, -6000)]),
    (31861811905308000, PairScoredRow.ofMoment 0x4a0 [(0x0, 20048), (0x1, 20584), (0x2, 20584), (0x3, 10556), (0x4, 20584), (0x5, 10556), (0x6, 10556), (0x7, -26737), (0x8, 20584), (0x9, 10556), (0xa, 10556), (0xb, -26737), (0x10, 20584), (0x11, 10556), (0x14, 10556), (0x15, -26737), (0x18, 10556), (0x19, -26737), (0x20, 20584), (0x22, 10556), (0x24, 10556), (0x26, -26737), (0x28, 10556), (0x2a, -26737), (0x30, 10556), (0x34, -26737), (0x38, -26737)])
  ]

private theorem rowsOK3 : semanticRows3.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData3 := by
  simp only [semanticRows3, Erdos23Certificate89H8Core.pairData3, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup3 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group3.group.evaluate B (degreePrunedRootSource B 6 0x4a0) = Erdos23Certificate89H8Core.g3 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a0 semanticRows3).evaluate B
    (degreePrunedRootSource B 6 0x4a0) = _
  exact core_pairScore 0x4a0 semanticRows3 B _ _ rowsOK3

theorem coreGroup4 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group4.group.evaluate B (degreePrunedRootSource B 4 0x0) = Erdos23Certificate89H8Core.g4 B := by
  have autosOK : Erdos23Certificate89H8Core.autos4 = compactRootLists (matrix 4 0x0) 4 (matrix 4 0x0) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group4.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos4 autosOK

private def semanticRows5 : List (ℕ × PairScoredRow 25 6 89 89 0xce0) := [
    (626978307083436000, PairScoredRow.ofMoment 0xce0 [(0x1, -23156), (0x2, 23156), (0x5, -46467), (0x6, 46467), (0x9, -46467), (0xa, 46467), (0x10, 4009), (0x14, 8044), (0x18, 8044), (0x20, -4009), (0x24, -8044), (0x28, -8044)]),
    (187921041816816000, PairScoredRow.ofMoment 0xce0 [(0x5, 49578), (0x6, -49578), (0x9, -49578), (0xa, 49578), (0x14, 6484), (0x18, -6484), (0x24, -6484), (0x28, 6484)]),
    (324569365301412000, PairScoredRow.ofMoment 0xce0 [(0x5, -28478), (0x6, -28478), (0x7, 29631), (0x9, 28478), (0xa, 28478), (0xb, -29631), (0x14, 28478), (0x18, -28478), (0x24, 28478), (0x28, -28478), (0x34, -29631), (0x38, 29631)]),
    (142018976866536000, PairScoredRow.ofMoment 0xce0 [(0x4, -43489), (0x5, -27702), (0x6, -27702), (0x7, -4422), (0x8, 43489), (0x9, 27702), (0xa, 27702), (0xb, 4422), (0x14, -27702), (0x18, 27702), (0x24, -27702), (0x28, 27702), (0x34, -4422), (0x38, 4422)]),
    (443130222457692000, PairScoredRow.ofMoment 0xce0 [(0x1, -11968), (0x2, -11968), (0x3, -18330), (0x5, 14241), (0x6, 14241), (0x7, 42227), (0x9, 14241), (0xa, 14241), (0xb, 42227), (0x10, 11968), (0x14, -14241), (0x18, -14241), (0x20, 11968), (0x24, -14241), (0x28, -14241), (0x30, 18330), (0x34, -42227), (0x38, -42227)]),
    (1912900216889970000, PairScoredRow.ofMoment 0xce0 [(0x4, 17919), (0x5, 25570), (0x6, 25570), (0x7, 32122), (0x8, -17919), (0x9, -25570), (0xa, -25570), (0xb, -32122), (0x14, 25570), (0x18, -25570), (0x24, 25570), (0x28, -25570), (0x34, 32122), (0x38, -32122)]),
    (157856561153676000, PairScoredRow.ofMoment 0xce0 [(0x1, -10706), (0x2, -10706), (0x3, -19438), (0x5, -13460), (0x6, -13460), (0x7, -42827), (0x9, -13460), (0xa, -13460), (0xb, -42827), (0x10, 10706), (0x14, 13460), (0x18, 13460), (0x20, 10706), (0x24, 13460), (0x28, 13460), (0x30, 19438), (0x34, 42827), (0x38, 42827)]),
    (192289207107690000, PairScoredRow.ofMoment 0xce0 [(0x0, -6555), (0x1, 12499), (0x2, 12499), (0x3, -33072), (0x4, 54900), (0x5, -106), (0x6, -106), (0x7, -16707), (0x8, 54900), (0x9, -106), (0xa, -106), (0xb, -16707), (0x10, 12499), (0x14, -106), (0x18, -106), (0x20, 12499), (0x24, -106), (0x28, -106), (0x30, -33072), (0x34, -16707), (0x38, -16707)]),
    (12341832606180000, PairScoredRow.ofMoment 0xce0 [(0x0, 10337), (0x1, -34704), (0x2, -34704), (0x3, 6766), (0x4, 22191), (0x5, 20651), (0x6, 20651), (0x7, -12121), (0x8, 22191), (0x9, 20651), (0xa, 20651), (0xb, -12121), (0x10, -34704), (0x14, 20651), (0x18, 20651), (0x20, -34704), (0x24, 20651), (0x28, 20651), (0x30, 6766), (0x34, -12121), (0x38, -12121)]),
    (291187731317175000000000000, PairScoredRow.ofCut 0xce0 0x2 0x111011001100aba 0x0),
    (257140989927360000, PairScoredRow.ofMoment 0xce0 [(0x0, 2688), (0x1, 29798), (0x2, 29798), (0x3, -27644), (0x4, -29754), (0x5, -18969), (0x6, -18969), (0x7, 8119), (0x8, -29754), (0x9, -18969), (0xa, -18969), (0xb, 8119), (0x10, 29798), (0x14, -18969), (0x18, -18969), (0x20, 29798), (0x24, -18969), (0x28, -18969), (0x30, -27644), (0x34, 8119), (0x38, 8119)])
  ]

private theorem rowsOK5 : semanticRows5.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData5 := by
  simp only [semanticRows5, Erdos23Certificate89H8Core.pairData5, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup5 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group5.group.evaluate B (degreePrunedRootSource B 6 0xce0) = Erdos23Certificate89H8Core.g5 B := by
  change (EvaluatedRootGroup.prunedPair 0xce0 semanticRows5).evaluate B
    (degreePrunedRootSource B 6 0xce0) = _
  exact core_pairScore 0xce0 semanticRows5 B _ _ rowsOK5

private def semanticRows6 : List (ℕ × PairScoredRow 25 6 89 89 0xdf8) := [
    (62699964742800000, PairScoredRow.ofMoment 0xdf8 [(0x1, -4347), (0x2, -4347), (0x3, 59316), (0x4, -30577), (0x5, 381), (0x6, 381), (0x7, 22552), (0x8, 4347), (0x10, 4347), (0x18, -59316), (0x20, 30577), (0x28, -381), (0x30, -381), (0x38, -22552)]),
    (348007160873988000, PairScoredRow.ofMoment 0xdf8 [(0x0, 62957), (0x1, -2058), (0x2, -2058), (0x3, -18525), (0x4, 20708), (0x5, 96), (0x6, 96), (0x7, -47039), (0x8, -2058), (0x10, -2058), (0x18, -18525), (0x20, 20708), (0x24, 7081), (0x28, 96), (0x30, 96), (0x38, -47039)]),
    (351259531006230000000000000, PairScoredRow.ofCut 0xdf8 0x13 0x11100000171 0x0),
    (2779811066527110000000000000, PairScoredRow.ofCut 0xdf8 0x7 0x101010101010101 0x0),
    (718728578019144000, PairScoredRow.ofMoment 0xdf8 [(0x1, 35950), (0x2, 35950), (0x3, -10461), (0x4, -32964), (0x5, -16246), (0x6, -16246), (0x7, -26291), (0x8, -35950), (0x10, -35950), (0x18, 10461), (0x20, 32964), (0x28, 16246), (0x30, 16246), (0x38, 26291)]),
    (1054402035942024000, PairScoredRow.ofMoment 0xdf8 [(0x1, -20188), (0x2, -20188), (0x3, -37711), (0x4, 15538), (0x5, -33607), (0x6, -33607), (0x7, -16203), (0x8, 20188), (0x10, 20188), (0x18, 37711), (0x20, -15538), (0x28, 33607), (0x30, 33607), (0x38, 16203)]),
    (208187763807870000000000000, PairScoredRow.ofCut 0xdf8 0x9 0x1010011000100d4 0x0),
    (3726285834147030000000000000, PairScoredRow.ofCut 0xdf8 0x19 0x10111000000d5 0x0),
    (851623033274244000, PairScoredRow.ofMoment 0xdf8 [(0x1, 18955), (0x2, 18955), (0x3, -11002), (0x4, 22802), (0x5, 42647), (0x6, 42647), (0x7, 1704), (0x8, -18955), (0x10, -18955), (0x18, 11002), (0x20, -22802), (0x28, -42647), (0x30, -42647), (0x38, -1704)]),
    (472993494157800000, PairScoredRow.ofMoment 0xdf8 [(0x1, 5608), (0x2, 5608), (0x3, 30374), (0x4, 9979), (0x5, 39529), (0x6, 39529), (0x7, 28104), (0x8, -5608), (0x10, -5608), (0x18, -30374), (0x20, -9979), (0x28, -39529), (0x30, -39529), (0x38, -28104)]),
    (1562783918628240000000000000, PairScoredRow.ofUpper 0xdf8)
  ]

private theorem rowsOK6 : semanticRows6.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData6 := by
  simp only [semanticRows6, Erdos23Certificate89H8Core.pairData6, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup6 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group6.group.evaluate B (degreePrunedRootSource B 6 0xdf8) = Erdos23Certificate89H8Core.g6 B := by
  change (EvaluatedRootGroup.prunedPair 0xdf8 semanticRows6).evaluate B
    (degreePrunedRootSource B 6 0xdf8) = _
  exact core_pairScore 0xdf8 semanticRows6 B _ _ rowsOK6

private def semanticRows9 : List (ℕ × PairScoredRow 25 6 89 89 0xde) := [
    (343005390590940000000000000, PairScoredRow.ofCut 0xde 0x3 0x1111111111111110 0x0),
    (958091705982180000000000000, PairScoredRow.ofCut 0xde 0x23 0x1000000011111115 0x0),
    (156836628177768000, PairScoredRow.ofMoment 0xde [(0x1, 38229), (0x2, -38229), (0x21, 59486), (0x22, -59486)]),
    (492199126794144000, PairScoredRow.ofMoment 0xde [(0x1, -48879), (0x2, 48879), (0x21, -51096), (0x22, 51096)]),
    (441443657765880000000000000, PairScoredRow.ofCut 0xde 0xc 0x1111000f0111000c 0x0),
    (1496235917151360000, PairScoredRow.ofMoment 0xde [(0x0, -25), (0x1, -11380), (0x2, -11380), (0x3, 31322), (0x4, 26385), (0x8, 26385), (0xc, -7606), (0x10, 26385), (0x14, -7606), (0x18, -7606), (0x1c, 7529), (0x20, -62281), (0x21, -18756), (0x22, -18756), (0x23, -14556), (0x24, -18034), (0x28, -18034), (0x2c, -5768), (0x30, -18034), (0x34, -5768), (0x38, -5768), (0x3c, 23904)])
  ]

private theorem rowsOK9 : semanticRows9.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData9 := by
  simp only [semanticRows9, Erdos23Certificate89H8Core.pairData9, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup9 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group9.group.evaluate B (degreePrunedRootSource B 6 0xde) = Erdos23Certificate89H8Core.g9 B := by
  change (EvaluatedRootGroup.prunedPair 0xde semanticRows9).evaluate B
    (degreePrunedRootSource B 6 0xde) = _
  exact core_pairScore 0xde semanticRows9 B _ _ rowsOK9

private def semanticRows10 : List (ℕ × PairScoredRow 25 6 89 89 0xcec) := [
    (8740217573079300000000000000, PairScoredRow.ofCut 0xcec 0xa 0x11100110011002a 0x0)
  ]

private theorem rowsOK10 : semanticRows10.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData10 := by
  simp only [semanticRows10, Erdos23Certificate89H8Core.pairData10, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup10 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group10.group.evaluate B (degreePrunedRootSource B 6 0xcec) = Erdos23Certificate89H8Core.g10 B := by
  change (EvaluatedRootGroup.prunedPair 0xcec semanticRows10).evaluate B
    (degreePrunedRootSource B 6 0xcec) = _
  exact core_pairScore 0xcec semanticRows10 B _ _ rowsOK10

private def semanticRows11 : List (ℕ × PairScoredRow 25 6 89 89 0xc) := [
    (114626104101432000, PairScoredRow.ofMoment 0xc [(0x13, -35355), (0x15, 35355), (0x1a, 35355), (0x1c, -35355), (0x23, 35355), (0x25, -35355), (0x2a, -35355), (0x2c, 35355)]),
    (15134877226854000, PairScoredRow.ofMoment 0xc [(0x0, -70227), (0x1, 16120), (0x2, 16120), (0x3, 15620), (0x4, 16120), (0x5, 15620), (0x8, 16120), (0xa, 15620), (0xc, 15620), (0x10, 3967), (0x11, -1412), (0x12, -1412), (0x13, 15224), (0x14, -1412), (0x15, 15224), (0x18, -1412), (0x1a, 15224), (0x1c, 15224), (0x20, 3967), (0x21, -1412), (0x22, -1412), (0x23, 15224), (0x24, -1412), (0x25, 15224), (0x28, -1412), (0x2a, 15224), (0x2c, 15224), (0x30, 12627), (0x31, -7778), (0x32, -7778), (0x33, 13692), (0x34, -7778), (0x35, 13692), (0x38, -7778), (0x3a, 13692), (0x3c, 13692)]),
    (2824750275454800000000000000, PairScoredRow.ofCut 0xc 0x0 0x153f153e153e1428 0x0),
    (451684906058925000000000000, PairScoredRow.ofCut 0xc 0x3 0x1537153115311110 0x0),
    (1271137623954660000000000000, PairScoredRow.ofLower 0xc)
  ]

private theorem rowsOK11 : semanticRows11.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData11 := by
  simp only [semanticRows11, Erdos23Certificate89H8Core.pairData11, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup11 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group11.group.evaluate B (degreePrunedRootSource B 6 0xc) = Erdos23Certificate89H8Core.g11 B := by
  change (EvaluatedRootGroup.prunedPair 0xc semanticRows11).evaluate B
    (degreePrunedRootSource B 6 0xc) = _
  exact core_pairScore 0xc semanticRows11 B _ _ rowsOK11

private def semanticRows12 : List (ℕ × PairScoredRow 25 6 89 89 0xd78) := [
    (1183173739868736000, PairScoredRow.ofMoment 0xd78 [(0x1, -11926), (0x2, 12946), (0x3, 40376), (0x4, 12946), (0x5, 40376), (0x6, 35525), (0x7, -292), (0x8, 11926), (0x10, -12946), (0x18, -40376), (0x20, -12946), (0x28, -40376), (0x30, -35525), (0x38, 292)]),
    (1735203740636520000000000000, PairScoredRow.ofCut 0xd78 0x36 0x1010000010f 0x0),
    (11537454047149800000000000000, PairScoredRow.ofLower 0xd78)
  ]

private theorem rowsOK12 : semanticRows12.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData12 := by
  simp only [semanticRows12, Erdos23Certificate89H8Core.pairData12, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup12 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group12.group.evaluate B (degreePrunedRootSource B 6 0xd78) = Erdos23Certificate89H8Core.g12 B := by
  change (EvaluatedRootGroup.prunedPair 0xd78 semanticRows12).evaluate B
    (degreePrunedRootSource B 6 0xd78) = _
  exact core_pairScore 0xd78 semanticRows12 B _ _ rowsOK12

private def semanticRows13 : List (ℕ × PairScoredRow 25 6 89 89 0x3) := [
    (173642657625360000000000000, PairScoredRow.ofCut 0x3 0x2 0x5753535253525212 0x0),
    (2412654672498840000000000000, PairScoredRow.ofCut 0x3 0x3f 0x100010117 0x0),
    (615697733199780000000000000, PairScoredRow.ofCut 0x3 0x39 0x40405440545455 0x0),
    (264743911097820000000000000, PairScoredRow.ofCut 0x3 0x3f 0x1010101010115 0x0),
    (299594726184600000000000000, PairScoredRow.ofLower 0x3)
  ]

private theorem rowsOK13 : semanticRows13.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData13 := by
  simp only [semanticRows13, Erdos23Certificate89H8Core.pairData13, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup13 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group13.group.evaluate B (degreePrunedRootSource B 6 0x3) = Erdos23Certificate89H8Core.g13 B := by
  change (EvaluatedRootGroup.prunedPair 0x3 semanticRows13).evaluate B
    (degreePrunedRootSource B 6 0x3) = _
  exact core_pairScore 0x3 semanticRows13 B _ _ rowsOK13

private def semanticRows14 : List (ℕ × PairScoredRow 25 6 89 89 0xd70) := [
    (1874607000983640000000000000, PairScoredRow.ofCut 0xd70 0x9 0x1010011000500d4 0x0),
    (390251897248752000, PairScoredRow.ofMoment 0xd70 [(0x1, 17271), (0x2, 17271), (0x3, 25858), (0x4, 17271), (0x5, 25858), (0x6, 25858), (0x7, 45816), (0x8, -17271), (0x10, -17271), (0x18, -25858), (0x20, -17271), (0x28, -25858), (0x30, -25858), (0x38, -45816)]),
    (9006980348520000, PairScoredRow.ofMoment 0xd70 [(0x0, 26575), (0x1, 17157), (0x2, 17157), (0x3, -33856), (0x4, 17157), (0x5, -33856), (0x6, -33856), (0x7, 17974), (0x8, 17157), (0x9, -1161), (0x10, 17157), (0x12, -1161), (0x18, -33856), (0x20, 17157), (0x24, -1161), (0x28, -33856), (0x30, -33856), (0x38, 17974)]),
    (1727502247398312000, PairScoredRow.ofMoment 0xd70 [(0x1, 16020), (0x2, 16020), (0x3, 27356), (0x4, 16020), (0x5, 27356), (0x6, 27356), (0x7, 44554), (0x8, -16020), (0x10, -16020), (0x18, -27356), (0x20, -16020), (0x28, -27356), (0x30, -27356), (0x38, -44554)]),
    (475683055044120000000000000, PairScoredRow.ofLower 0xd70)
  ]

private theorem rowsOK14 : semanticRows14.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData14 := by
  simp only [semanticRows14, Erdos23Certificate89H8Core.pairData14, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup14 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group14.group.evaluate B (degreePrunedRootSource B 6 0xd70) = Erdos23Certificate89H8Core.g14 B := by
  change (EvaluatedRootGroup.prunedPair 0xd70 semanticRows14).evaluate B
    (degreePrunedRootSource B 6 0xd70) = _
  exact core_pairScore 0xd70 semanticRows14 B _ _ rowsOK14

theorem coreGroup15 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group15.group.evaluate B (degreePrunedRootSource B 4 0x1e) = Erdos23Certificate89H8Core.g15 B := by
  have autosOK : Erdos23Certificate89H8Core.autos15 = compactRootLists (matrix 4 0x1e) 4 (matrix 4 0x1e) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group15.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos15 autosOK

private def semanticRows16 : List (ℕ × PairScoredRow 25 6 89 89 0xd) := [
    (357679417995900000000000000, PairScoredRow.ofCut 0xd 0x3d 0x4000500050415 0x0),
    (836419562082720000000000000, PairScoredRow.ofCut 0xd 0xc 0x537042704270006 0x0),
    (647491459243860000000000000, PairScoredRow.ofCut 0xd 0x5 0x1507150515050504 0x0),
    (867601870318260000000000000, PairScoredRow.ofCut 0xd 0x33 0x1111111111111111 0x0)
  ]

private theorem rowsOK16 : semanticRows16.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData16 := by
  simp only [semanticRows16, Erdos23Certificate89H8Core.pairData16, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup16 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group16.group.evaluate B (degreePrunedRootSource B 6 0xd) = Erdos23Certificate89H8Core.g16 B := by
  change (EvaluatedRootGroup.prunedPair 0xd semanticRows16).evaluate B
    (degreePrunedRootSource B 6 0xd) = _
  exact core_pairScore 0xd semanticRows16 B _ _ rowsOK16

private def semanticRows17 : List (ℕ × PairScoredRow 25 6 89 89 0x56) := [
    (106386698685960000000000000, PairScoredRow.ofCut 0x56 0x9 0x1115101d10150014 0x0),
    (242121452181840000000000000, PairScoredRow.ofCut 0x56 0x12 0x1010131a1010121a 0x0),
    (840088068933960000000000000, PairScoredRow.ofCut 0x56 0x12 0x1010121a1010121a 0x0)
  ]

private theorem rowsOK17 : semanticRows17.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData17 := by
  simp only [semanticRows17, Erdos23Certificate89H8Core.pairData17, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup17 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group17.group.evaluate B (degreePrunedRootSource B 6 0x56) = Erdos23Certificate89H8Core.g17 B := by
  change (EvaluatedRootGroup.prunedPair 0x56 semanticRows17).evaluate B
    (degreePrunedRootSource B 6 0x56) = _
  exact core_pairScore 0x56 semanticRows17 B _ _ rowsOK17

private def semanticRows18 : List (ℕ × PairScoredRow 25 6 89 89 0x455) := [
    (222861791212830000000000000, PairScoredRow.ofCut 0x455 0x3c 0x400040227 0x0),
    (1271137623954660000000000000, PairScoredRow.ofCut 0x455 0x3e 0x1000100010223 0x0),
    (7647002531409780000000000000, PairScoredRow.ofLower 0x455)
  ]

private theorem rowsOK18 : semanticRows18.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData18 := by
  simp only [semanticRows18, Erdos23Certificate89H8Core.pairData18, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup18 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group18.group.evaluate B (degreePrunedRootSource B 6 0x455) = Erdos23Certificate89H8Core.g18 B := by
  change (EvaluatedRootGroup.prunedPair 0x455 semanticRows18).evaluate B
    (degreePrunedRootSource B 6 0x455) = _
  exact core_pairScore 0x455 semanticRows18 B _ _ rowsOK18

private def semanticRows19 : List (ℕ × PairScoredRow 25 6 89 89 0xec) := [
    (720494745583536000000000000, PairScoredRow.ofCut 0xec 0x2b 0x11001100110015 0x0),
    (645657205818240000000000000, PairScoredRow.ofCut 0xec 0x35 0x5040100050d 0x0)
  ]

private theorem rowsOK19 : semanticRows19.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData19 := by
  simp only [semanticRows19, Erdos23Certificate89H8Core.pairData19, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup19 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group19.group.evaluate B (degreePrunedRootSource B 6 0xec) = Erdos23Certificate89H8Core.g19 B := by
  change (EvaluatedRootGroup.prunedPair 0xec semanticRows19).evaluate B
    (degreePrunedRootSource B 6 0xec) = _
  exact core_pairScore 0xec semanticRows19 B _ _ rowsOK19

private def semanticRows20 : List (ℕ × PairScoredRow 25 6 89 89 0x4ad) := [
    (6460240565033640000000000000, PairScoredRow.ofCut 0x4ad 0x2a 0x11000001330032 0x0),
    (5029522893050040000000000000, PairScoredRow.ofCut 0x4ad 0x3c 0x400020427 0x0),
    (2256131713512600000000000000, PairScoredRow.ofCut 0x4ad 0x3a 0x11100000133 0x0),
    (6089721373058400000000000000, PairScoredRow.ofLower 0x4ad)
  ]

private theorem rowsOK20 : semanticRows20.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData20 := by
  simp only [semanticRows20, Erdos23Certificate89H8Core.pairData20, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup20 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group20.group.evaluate B (degreePrunedRootSource B 6 0x4ad) = Erdos23Certificate89H8Core.g20 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ad semanticRows20).evaluate B
    (degreePrunedRootSource B 6 0x4ad) = _
  exact core_pairScore 0x4ad semanticRows20 B _ _ rowsOK20

theorem coreGroup21 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group21.group.evaluate B (degreePrunedRootSource B 4 0xd) = Erdos23Certificate89H8Core.g21 B := by
  have autosOK : Erdos23Certificate89H8Core.autos21 = compactRootLists (matrix 4 0xd) 4 (matrix 4 0xd) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group21.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos21 autosOK

private def semanticRows22 : List (ℕ × PairScoredRow 25 6 89 89 0xce2) := [
    (855735622533792000, PairScoredRow.ofMoment 0xce2 [(0x0, -6032), (0x1, -25896), (0x2, 5575), (0x3, 44349), (0x4, -29989), (0x6, 13281), (0x8, -10495), (0x9, 47686), (0xa, 35394), (0xb, 117), (0x10, -23124), (0x14, -13977), (0x18, 14859), (0x20, -23124), (0x24, -13977), (0x28, 14859), (0x30, -4032), (0x34, -6630), (0x38, 24912)]),
    (56289731718528000, PairScoredRow.ofMoment 0xce2 [(0x0, 3802), (0x1, 41325), (0x2, 5809), (0x3, -7907), (0x4, -25980), (0x6, -2649), (0x8, -6526), (0x9, 8470), (0xa, 690), (0xb, 46440), (0x10, -28187), (0x14, 2398), (0x18, 704), (0x20, -28187), (0x24, 2398), (0x28, 704), (0x30, 36785), (0x34, -20098), (0x38, -43238)]),
    (3921633823975560000000000000, PairScoredRow.ofCut 0xce2 0x39 0x1000100555 0x0),
    (793547826060528000, PairScoredRow.ofMoment 0xce2 [(0x10, -45794), (0x14, -44042), (0x18, -31035), (0x20, 45794), (0x24, 44042), (0x28, 31035)]),
    (671336753776920000000000000, PairScoredRow.ofCut 0xce2 0xb 0x111001100110050 0x0),
    (3888617262314400000000000000, PairScoredRow.ofCut 0xce2 0x6 0x111010101010b02 0x0),
    (2667004480851480000000000000, PairScoredRow.ofCut 0xce2 0x7 0x101010101010505 0x0),
    (2655998960297760000000000000, PairScoredRow.ofCut 0xce2 0x38 0x1000100a5a 0x0),
    (1265634863677800000000000000, PairScoredRow.ofCut 0xce2 0x38 0x1000100010085e 0x0)
  ]

private theorem rowsOK22 : semanticRows22.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData22 := by
  simp only [semanticRows22, Erdos23Certificate89H8Core.pairData22, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup22 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group22.group.evaluate B (degreePrunedRootSource B 6 0xce2) = Erdos23Certificate89H8Core.g22 B := by
  change (EvaluatedRootGroup.prunedPair 0xce2 semanticRows22).evaluate B
    (degreePrunedRootSource B 6 0xce2) = _
  exact core_pairScore 0xce2 semanticRows22 B _ _ rowsOK22

private def semanticRows23 : List (ℕ × PairScoredRow 25 6 89 89 0x1) := [
    (2228312203224030000000000000, PairScoredRow.ofCut 0x1 0x0 0x7777777677767660 0x0),
    (1001808079292790000000000000, PairScoredRow.ofLower 0x1)
  ]

private theorem rowsOK23 : semanticRows23.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData23 := by
  simp only [semanticRows23, Erdos23Certificate89H8Core.pairData23, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup23 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group23.group.evaluate B (degreePrunedRootSource B 6 0x1) = Erdos23Certificate89H8Core.g23 B := by
  change (EvaluatedRootGroup.prunedPair 0x1 semanticRows23).evaluate B
    (degreePrunedRootSource B 6 0x1) = _
  exact core_pairScore 0x1 semanticRows23 B _ _ rowsOK23

private def semanticRows24 : List (ℕ × PairScoredRow 25 6 89 89 0xb) := [
    (223167500117100000000000000, PairScoredRow.ofCut 0xb 0xe 0x1557011701170002 0x0),
    (202990712435280000000000000, PairScoredRow.ofCut 0xb 0x33 0x1000511051105551 0x0),
    (358902253612980000000000000, PairScoredRow.ofCut 0xb 0x35 0x504050505054505 0x0),
    (776500616845800000000000000, PairScoredRow.ofUpper 0xb)
  ]

private theorem rowsOK24 : semanticRows24.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData24 := by
  simp only [semanticRows24, Erdos23Certificate89H8Core.pairData24, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup24 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group24.group.evaluate B (degreePrunedRootSource B 6 0xb) = Erdos23Certificate89H8Core.g24 B := by
  change (EvaluatedRootGroup.prunedPair 0xb semanticRows24).evaluate B
    (degreePrunedRootSource B 6 0xb) = _
  exact core_pairScore 0xb semanticRows24 B _ _ rowsOK24

private def semanticRows25 : List (ℕ × PairScoredRow 25 6 89 89 0x454) := [
    (2718363576768840000000000000, PairScoredRow.ofCut 0x454 0x0 0x1115111411143228 0x0),
    (63109496117052000, PairScoredRow.ofMoment 0x454 [(0x1, -20331), (0x2, 20331), (0x4, 12256), (0x5, -4606), (0x8, 12256), (0x9, -4606), (0xc, -6885), (0xd, 62639), (0x10, -12256), (0x12, 4606), (0x1c, -11677), (0x20, -12256), (0x22, 4606), (0x2c, -11677), (0x30, 6885), (0x32, -62639), (0x34, 11677), (0x38, 11677)]),
    (182613393261684000, PairScoredRow.ofMoment 0x454 [(0x1, -52465), (0x2, 52465), (0x4, -6581), (0x5, 4138), (0x8, -6581), (0x9, 4138), (0xc, 186), (0xd, 43787), (0x10, 6581), (0x12, -4138), (0x1c, 10228), (0x20, 6581), (0x22, -4138), (0x2c, 10228), (0x30, -186), (0x32, -43787), (0x34, -10228), (0x38, -10228)]),
    (914041508710176000, PairScoredRow.ofMoment 0x454 [(0x1, 43229), (0x2, -43229), (0x4, 6713), (0x5, 29644), (0x8, 6713), (0x9, 29644), (0xc, 23901), (0xd, 8185), (0x10, -6713), (0x12, -29644), (0x1c, 17961), (0x20, -6713), (0x22, -29644), (0x2c, 17961), (0x30, -23901), (0x32, -8185), (0x34, -17961), (0x38, -17961)]),
    (9823671947628000, PairScoredRow.ofMoment 0x454 [(0x1, 52401), (0x2, -52401), (0x4, 22309), (0x5, -5659), (0x8, 22309), (0x9, -5659), (0xc, 5742), (0xd, 33055), (0x10, -22309), (0x12, 5659), (0x1c, -5877), (0x20, -22309), (0x22, 5659), (0x2c, -5877), (0x30, -5742), (0x32, -33055), (0x34, 5877), (0x38, 5877)]),
    (2498852727756000, PairScoredRow.ofMoment 0x454 [(0x0, -55451), (0x1, -22864), (0x2, -22864), (0x3, -3546), (0x4, 11552), (0x5, 18592), (0x8, 11552), (0x9, 18592), (0xc, 33413), (0xd, 14704), (0x10, 11552), (0x12, 18592), (0x14, -7976), (0x18, -7976), (0x1c, -1576), (0x20, 11552), (0x22, 18592), (0x24, -7976), (0x28, -7976), (0x2c, -1576), (0x30, 33413), (0x32, 14704), (0x34, -1576), (0x38, -1576), (0x3c, 31954)]),
    (580348638004212000, PairScoredRow.ofMoment 0x454 [(0x0, -43073), (0x1, -4233), (0x2, -4233), (0x3, 26015), (0x4, 14736), (0x5, 12469), (0x8, 14736), (0x9, 12469), (0xc, 13446), (0xd, -8011), (0x10, 14736), (0x12, 12469), (0x14, -26574), (0x18, -26574), (0x1c, -9048), (0x20, 14736), (0x22, 12469), (0x24, -26574), (0x28, -26574), (0x2c, -9048), (0x30, 13446), (0x32, -8011), (0x34, -9048), (0x38, -9048), (0x3c, 47952)]),
    (1641352970071584000, PairScoredRow.ofMoment 0x454 [(0x0, 9364), (0x1, 13362), (0x2, 13362), (0x3, 46735), (0x4, 1899), (0x5, 7308), (0x8, 1899), (0x9, 7308), (0xc, -9041), (0xd, -24507), (0x10, 1899), (0x12, 7308), (0x14, -10664), (0x18, -10664), (0x1c, -33267), (0x20, 1899), (0x22, 7308), (0x24, -10664), (0x28, -10664), (0x2c, -33267), (0x30, -9041), (0x32, -24507), (0x34, -33267), (0x38, -33267), (0x3c, -29947)]),
    (1359375883899264000, PairScoredRow.ofMoment 0x454 [(0x0, 13837), (0x1, 14485), (0x2, 14485), (0x3, 49375), (0x4, -5760), (0x5, 10330), (0x8, -5760), (0x9, 10330), (0xc, -12823), (0xd, -30120), (0x10, -5760), (0x12, 10330), (0x14, -18953), (0x18, -18953), (0x1c, -26293), (0x20, -5760), (0x22, 10330), (0x24, -18953), (0x28, -18953), (0x2c, -26293), (0x30, -12823), (0x32, -30120), (0x34, -26293), (0x38, -26293), (0x3c, -6780)]),
    (1261966356826560000000000000, PairScoredRow.ofUpper 0x454)
  ]

private theorem rowsOK25 : semanticRows25.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData25 := by
  simp only [semanticRows25, Erdos23Certificate89H8Core.pairData25, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup25 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group25.group.evaluate B (degreePrunedRootSource B 6 0x454) = Erdos23Certificate89H8Core.g25 B := by
  change (EvaluatedRootGroup.prunedPair 0x454 semanticRows25).evaluate B
    (degreePrunedRootSource B 6 0x454) = _
  exact core_pairScore 0x454 semanticRows25 B _ _ rowsOK25

private def semanticRows26 : List (ℕ × PairScoredRow 25 6 89 89 0x4de) := [
    (156522958986240000000000000, PairScoredRow.ofCut 0x4de 0x1c 0x11111150000000d 0x0),
    (210327726137760000000000000, PairScoredRow.ofCut 0x4de 0x1c 0x101150000000e 0x0),
    (535602000281040000000000000, PairScoredRow.ofCut 0x4de 0x23 0x1000000011111115 0x0)
  ]

private theorem rowsOK26 : semanticRows26.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData26 := by
  simp only [semanticRows26, Erdos23Certificate89H8Core.pairData26, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup26 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group26.group.evaluate B (degreePrunedRootSource B 6 0x4de) = Erdos23Certificate89H8Core.g26 B := by
  change (EvaluatedRootGroup.prunedPair 0x4de semanticRows26).evaluate B
    (degreePrunedRootSource B 6 0x4de) = _
  exact core_pairScore 0x4de semanticRows26 B _ _ rowsOK26

private def semanticRows27 : List (ℕ × PairScoredRow 25 6 89 89 0x4ac) := [
    (2157082028529120000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x111051101310110 0x0),
    (398202699909168000, PairScoredRow.ofMoment 0x4ac [(0x0, 37853), (0x1, -30276), (0x2, -30276), (0x3, -33024), (0x4, 27842), (0x5, -16071), (0x8, 27842), (0xa, -16071), (0x10, 5739), (0x11, -24621), (0x14, -8151), (0x15, -17711), (0x18, 25667), (0x20, 5739), (0x22, -24621), (0x24, 25667), (0x28, -8151), (0x2a, -17711), (0x30, -7766), (0x34, 8943), (0x38, 8943)]),
    (2164419042231600000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x110051001300530 0x0),
    (851093589487680000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x111051001310510 0x0),
    (282475027545480000000000000, PairScoredRow.ofCut 0x4ac 0x27 0x101010101030103 0x0),
    (6280483729322880000000000000, PairScoredRow.ofUpper 0x4ac)
  ]

private theorem rowsOK27 : semanticRows27.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData27 := by
  simp only [semanticRows27, Erdos23Certificate89H8Core.pairData27, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup27 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group27.group.evaluate B (degreePrunedRootSource B 6 0x4ac) = Erdos23Certificate89H8Core.g27 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ac semanticRows27).evaluate B
    (degreePrunedRootSource B 6 0x4ac) = _
  exact core_pairScore 0x4ac semanticRows27 B _ _ rowsOK27

private def semanticRows28 : List (ℕ × PairScoredRow 25 6 89 89 0xce6) := [
    (3795070337607780000000000000, PairScoredRow.ofCut 0xce6 0xb 0x111001100110011 0x0),
    (187093849413240000000000000, PairScoredRow.ofCut 0xce6 0x3 0x111011001100710 0x0),
    (7777234524628800000000000000, PairScoredRow.ofCut 0xce6 0x6 0x111010101010b02 0x0),
    (3716197440306120000000000000, PairScoredRow.ofCut 0xce6 0x38 0x100010081e 0x0),
    (2311159316281200000000000000, PairScoredRow.ofCut 0xce6 0x3 0x110011001100710 0x0),
    (5378031043917840000000000000, PairScoredRow.ofCut 0xce6 0x34 0x10001000f0e 0x1),
    (1715026952954700000000000000, PairScoredRow.ofCut 0xce6 0x7 0x101010101010701 0x0),
    (130231993219020000000000000, PairScoredRow.ofCut 0xce6 0x3 0x110011001100f10 0x0),
    (8191775798818920000000000000, PairScoredRow.ofUpper 0xce6)
  ]

private theorem rowsOK28 : semanticRows28.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData28 := by
  simp only [semanticRows28, Erdos23Certificate89H8Core.pairData28, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup28 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group28.group.evaluate B (degreePrunedRootSource B 6 0xce6) = Erdos23Certificate89H8Core.g28 B := by
  change (EvaluatedRootGroup.prunedPair 0xce6 semanticRows28).evaluate B
    (degreePrunedRootSource B 6 0xce6) = _
  exact core_pairScore 0xce6 semanticRows28 B _ _ rowsOK28

theorem coreGroup29 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group29.group.evaluate B (degreePrunedRootSource B 3 0x3) = Erdos23Certificate89H8Core.g29 B := by
  have autosOK : Erdos23Certificate89H8Core.autos29 = compactRootLists (matrix 3 0x3) 3 (matrix 3 0x3) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group29.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos29 autosOK

theorem coreGroup30 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group30.group.evaluate B (degreePrunedRootSource B 4 0x1) = Erdos23Certificate89H8Core.g30 B := by
  have autosOK : Erdos23Certificate89H8Core.autos30 = compactRootLists (matrix 4 0x1) 4 (matrix 4 0x1) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group30.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos30 autosOK

theorem coreGroup31 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group31.group.evaluate B (degreePrunedRootSource B 4 0xb) = Erdos23Certificate89H8Core.g31 B := by
  have autosOK : Erdos23Certificate89H8Core.autos31 = compactRootLists (matrix 4 0xb) 4 (matrix 4 0xb) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group31.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos31 autosOK

private def semanticRows32 : List (ℕ × PairScoredRow 25 6 89 89 0x4c) := [
    (5165257646545920000000000000, PairScoredRow.ofCut 0x4c 0x3f 0x100010117 0x0),
    (814408520975280000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xe0004042f 0x0),
    (36685068512400000000000000, PairScoredRow.ofCut 0x4c 0x1a 0x1010103b0010103a 0x0)
  ]

private theorem rowsOK32 : semanticRows32.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData32 := by
  simp only [semanticRows32, Erdos23Certificate89H8Core.pairData32, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup32 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group32.group.evaluate B (degreePrunedRootSource B 6 0x4c) = Erdos23Certificate89H8Core.g32 B := by
  change (EvaluatedRootGroup.prunedPair 0x4c semanticRows32).evaluate B
    (degreePrunedRootSource B 6 0x4c) = _
  exact core_pairScore 0x4c semanticRows32 B _ _ rowsOK32

private def semanticRows33 : List (ℕ × PairScoredRow 25 6 89 89 0x44c) := [
    (2162584788805980000000000000, PairScoredRow.ofCut 0x44c 0x5 0x1505050505050505 0x0),
    (495766690428240000, PairScoredRow.ofMoment 0x44c [(0x0, -10391), (0x1, -23869), (0x2, 10761), (0x3, 33059), (0x4, 10761), (0x5, 33059), (0x8, -33339), (0xa, 3438), (0xc, 3438), (0x10, -33339), (0x12, 3438), (0x14, 3438), (0x18, -13003), (0x1a, 4268), (0x1c, 4268), (0x20, -33339), (0x22, 3438), (0x24, 3438), (0x28, -13003), (0x2a, 4268), (0x2c, 4268), (0x30, -13003), (0x32, 4268), (0x34, 4268), (0x38, 52135), (0x3a, -9084), (0x3c, -9084)])
  ]

private theorem rowsOK33 : semanticRows33.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData33 := by
  simp only [semanticRows33, Erdos23Certificate89H8Core.pairData33, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup33 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group33.group.evaluate B (degreePrunedRootSource B 6 0x44c) = Erdos23Certificate89H8Core.g33 B := by
  change (EvaluatedRootGroup.prunedPair 0x44c semanticRows33).evaluate B
    (degreePrunedRootSource B 6 0x44c) = _
  exact core_pairScore 0x44c semanticRows33 B _ _ rowsOK33

private def semanticRows34 : List (ℕ × PairScoredRow 25 6 89 89 0x1e) := [
    (284309280971100000000000000, PairScoredRow.ofCut 0x1e 0x3c 0x8000e010f 0x0),
    (169209878513445000000000000, PairScoredRow.ofCut 0x1e 0x1c 0xf111f0008000e 0x0)
  ]

private theorem rowsOK34 : semanticRows34.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData34 := by
  simp only [semanticRows34, Erdos23Certificate89H8Core.pairData34, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup34 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group34.group.evaluate B (degreePrunedRootSource B 6 0x1e) = Erdos23Certificate89H8Core.g34 B := by
  change (EvaluatedRootGroup.prunedPair 0x1e semanticRows34).evaluate B
    (degreePrunedRootSource B 6 0x1e) = _
  exact core_pairScore 0x1e semanticRows34 B _ _ rowsOK34

private def semanticRows35 : List (ℕ × PairScoredRow 25 6 89 89 0x4a1) := [
    (988662596409180000000000000, PairScoredRow.ofCut 0x4a1 0x2 0x111055103320330 0x0),
    (571179403289880000, PairScoredRow.ofMoment 0x4a1 [(0x4, 5009), (0x5, -2434), (0x6, -2434), (0x8, -5009), (0x9, 2434), (0xa, 2434), (0x14, 46987), (0x15, 16543), (0x18, -46987), (0x19, -16543), (0x24, 46987), (0x26, 16543), (0x28, -46987), (0x2a, -16543), (0x34, -452), (0x38, 452)]),
    (651159966095100000000000000, PairScoredRow.ofCut 0x4a1 0x38 0x4400220676 0x0),
    (172419822008280000000000000, PairScoredRow.ofCut 0x4a1 0x0 0x111055403320660 0x0),
    (78404425928136000, PairScoredRow.ofMoment 0x4a1 [(0x5, 30004), (0x6, -30004), (0x9, -30004), (0xa, 30004), (0x14, 39996), (0x15, -316), (0x18, -39996), (0x19, 316), (0x24, -39996), (0x26, 316), (0x28, 39996), (0x2a, -316)])
  ]

private theorem rowsOK35 : semanticRows35.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData35 := by
  simp only [semanticRows35, Erdos23Certificate89H8Core.pairData35, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup35 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group35.group.evaluate B (degreePrunedRootSource B 6 0x4a1) = Erdos23Certificate89H8Core.g35 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a1 semanticRows35).evaluate B
    (degreePrunedRootSource B 6 0x4a1) = _
  exact core_pairScore 0x4a1 semanticRows35 B _ _ rowsOK35

private def semanticRows36 : List (ℕ × PairScoredRow 25 6 89 89 0x49e) := [
    (80707150727280000000000000, PairScoredRow.ofCut 0x49e 0x3 0x1111111111111110 0x0),
    (324662856334740000000000000, PairScoredRow.ofCut 0x49e 0x33 0x100011101115 0x0),
    (473237383809960000000000000, PairScoredRow.ofCut 0x49e 0x33 0x111110001113 0x0)
  ]

private theorem rowsOK36 : semanticRows36.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData36 := by
  simp only [semanticRows36, Erdos23Certificate89H8Core.pairData36, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup36 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group36.group.evaluate B (degreePrunedRootSource B 6 0x49e) = Erdos23Certificate89H8Core.g36 B := by
  change (EvaluatedRootGroup.prunedPair 0x49e semanticRows36).evaluate B
    (degreePrunedRootSource B 6 0x49e) = _
  exact core_pairScore 0x49e semanticRows36 B _ _ rowsOK36

theorem coreGroup37 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group37.group.evaluate B (degreePrunedRootSource B 3 0x1) = Erdos23Certificate89H8Core.g37 B := by
  have autosOK : Erdos23Certificate89H8Core.autos37 = compactRootLists (matrix 3 0x1) 3 (matrix 3 0x1) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group37.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos37 autosOK

private def semanticRows38 : List (ℕ × PairScoredRow 25 6 89 89 0x1df8) := [
    (341476846069590000000000000, PairScoredRow.ofCut 0x1df8 0x38 0xfe 0x1),
    (56478859110828000, PairScoredRow.ofMoment 0x1df8 [(0x1, 35639), (0x2, 35639), (0x3, -10360), (0x4, 35639), (0x5, -10360), (0x6, -10360), (0x7, 29456), (0x8, -35639), (0x10, -35639), (0x18, 10360), (0x20, -35639), (0x28, 10360), (0x30, 10360), (0x38, -29456)]),
    (66203507343204000, PairScoredRow.ofMoment 0x1df8 [(0x1, -38103), (0x2, -38103), (0x3, 14554), (0x4, -38103), (0x5, 14554), (0x6, 14554), (0x7, 2988), (0x8, 38103), (0x10, 38103), (0x18, -14554), (0x20, 38103), (0x28, -14554), (0x30, -14554), (0x38, -2988)]),
    (1334317464170460000000000000, PairScoredRow.ofUpper 0x1df8)
  ]

private theorem rowsOK38 : semanticRows38.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData38 := by
  simp only [semanticRows38, Erdos23Certificate89H8Core.pairData38, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup38 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group38.group.evaluate B (degreePrunedRootSource B 6 0x1df8) = Erdos23Certificate89H8Core.g38 B := by
  change (EvaluatedRootGroup.prunedPair 0x1df8 semanticRows38).evaluate B
    (degreePrunedRootSource B 6 0x1df8) = _
  exact core_pairScore 0x1df8 semanticRows38 B _ _ rowsOK38

private def semanticRows39 : List (ℕ × PairScoredRow 25 6 89 89 0x4ec) := [
    (6196108071744360000000000000, PairScoredRow.ofCut 0x4ec 0x3 0x110051001100530 0x0),
    (2241457686107640000000000000, PairScoredRow.ofCut 0x4ec 0x34 0x10005000100052a 0x0)
  ]

private theorem rowsOK39 : semanticRows39.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData39 := by
  simp only [semanticRows39, Erdos23Certificate89H8Core.pairData39, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup39 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group39.group.evaluate B (degreePrunedRootSource B 6 0x4ec) = Erdos23Certificate89H8Core.g39 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ec semanticRows39).evaluate B
    (degreePrunedRootSource B 6 0x4ec) = _
  exact core_pairScore 0x4ec semanticRows39 B _ _ rowsOK39

private def semanticRows40 : List (ℕ × PairScoredRow 25 6 89 89 0x4b) := [
    (405370007062020000000000000, PairScoredRow.ofCut 0x4b 0x1e 0x115155700000002 0x0),
    (490051373544810000000000000, PairScoredRow.ofCut 0x4b 0x31 0x555440005555 0x0),
    (916515295001460000000000000, PairScoredRow.ofUpper 0x4b)
  ]

private theorem rowsOK40 : semanticRows40.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData40 := by
  simp only [semanticRows40, Erdos23Certificate89H8Core.pairData40, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup40 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group40.group.evaluate B (degreePrunedRootSource B 6 0x4b) = Erdos23Certificate89H8Core.g40 B := by
  change (EvaluatedRootGroup.prunedPair 0x4b semanticRows40).evaluate B
    (degreePrunedRootSource B 6 0x4b) = _
  exact core_pairScore 0x4b semanticRows40 B _ _ rowsOK40

private def semanticRows41 : List (ℕ × PairScoredRow 25 6 89 89 0x456) := [
    (209104890520680000000000000, PairScoredRow.ofCut 0x456 0x32 0x100010101010131a 0x0),
    (689679288033120000000000000, PairScoredRow.ofCut 0x456 0x9 0x1015001500150015 0x0),
    (7931311812380880000000000000, PairScoredRow.ofLower 0x456)
  ]

private theorem rowsOK41 : semanticRows41.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData41 := by
  simp only [semanticRows41, Erdos23Certificate89H8Core.pairData41, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup41 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group41.group.evaluate B (degreePrunedRootSource B 6 0x456) = Erdos23Certificate89H8Core.g41 B := by
  change (EvaluatedRootGroup.prunedPair 0x456 semanticRows41).evaluate B
    (degreePrunedRootSource B 6 0x456) = _
  exact core_pairScore 0x456 semanticRows41 B _ _ rowsOK41

private def semanticRows42 : List (ℕ × PairScoredRow 25 6 89 89 0x4a3) := [
    (326497109760360000000000000, PairScoredRow.ofCut 0x4a3 0x39 0x4000110555 0x0),
    (942806260768680000000000000, PairScoredRow.ofCut 0x4a3 0xb 0x111011101110111 0x0),
    (3015512631719280000000000000, PairScoredRow.ofLower 0x4a3)
  ]

private theorem rowsOK42 : semanticRows42.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData42 := by
  simp only [semanticRows42, Erdos23Certificate89H8Core.pairData42, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup42 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group42.group.evaluate B (degreePrunedRootSource B 6 0x4a3) = Erdos23Certificate89H8Core.g42 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a3 semanticRows42).evaluate B
    (degreePrunedRootSource B 6 0x4a3) = _
  exact core_pairScore 0x4a3 semanticRows42 B _ _ rowsOK42

theorem coreGroup43 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group43.group.evaluate B (degreePrunedRootSource B 4 0x3) = Erdos23Certificate89H8Core.g43 B := by
  have autosOK : Erdos23Certificate89H8Core.autos43 = compactRootLists (matrix 4 0x3) 4 (matrix 4 0x3) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group43.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos43 autosOK

private def semanticRows44 : List (ℕ × PairScoredRow 25 6 89 89 0x5e) := [
    (106386698685960000000000000, PairScoredRow.ofCut 0x5e 0x23 0x1110100011151110 0x0),
    (3275976618157320000000000000, PairScoredRow.ofCut 0x5e 0x33 0x111110001115 0x0),
    (1280308891082760000000000000, PairScoredRow.ofCut 0x5e 0x1c 0x115111f0000000a 0x0),
    (9266648306232240000000000000, PairScoredRow.ofLower 0x5e)
  ]

private theorem rowsOK44 : semanticRows44.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData44 := by
  simp only [semanticRows44, Erdos23Certificate89H8Core.pairData44, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup44 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group44.group.evaluate B (degreePrunedRootSource B 6 0x5e) = Erdos23Certificate89H8Core.g44 B := by
  change (EvaluatedRootGroup.prunedPair 0x5e semanticRows44).evaluate B
    (degreePrunedRootSource B 6 0x5e) = _
  exact core_pairScore 0x5e semanticRows44 B _ _ rowsOK44

private def semanticRows45 : List (ℕ × PairScoredRow 25 6 89 89 0x4d) := [
    (660331233223200000000000000, PairScoredRow.ofCut 0x4d 0x1 0x1515153515141414 0x0),
    (939137753917440000000000000, PairScoredRow.ofCut 0x4d 0x1c 0x404042700040426 0x0),
    (1269303370529040000000000000, PairScoredRow.ofCut 0x4d 0x12 0x1500153211001522 0x0),
    (286143534396720000000000000, PairScoredRow.ofCut 0x4d 0x3e 0x1010301010103 0x0),
    (8166096250860240000000000000, PairScoredRow.ofLower 0x4d),
    (150408780900840000000000000, PairScoredRow.ofCut 0x4d 0x25 0x400000015151505 0x0)
  ]

private theorem rowsOK45 : semanticRows45.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData45 := by
  simp only [semanticRows45, Erdos23Certificate89H8Core.pairData45, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup45 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group45.group.evaluate B (degreePrunedRootSource B 6 0x4d) = Erdos23Certificate89H8Core.g45 B := by
  change (EvaluatedRootGroup.prunedPair 0x4d semanticRows45).evaluate B
    (degreePrunedRootSource B 6 0x4d) = _
  exact core_pairScore 0x4d semanticRows45 B _ _ rowsOK45

private def semanticRows46 : List (ℕ × PairScoredRow 25 6 89 89 0x44d) := [
    (1082209521115800000000000000, PairScoredRow.ofCut 0x44d 0x25 0x400000015151515 0x0),
    (616309151008320000000000000, PairScoredRow.ofCut 0x44d 0x1 0x1514141414141434 0x0),
    (119837890473840000000000000, PairScoredRow.ofCut 0x44d 0x3a 0x10101010101032 0x0),
    (1369575891129600000000000000, PairScoredRow.ofLower 0x44d)
  ]

private theorem rowsOK46 : semanticRows46.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData46 := by
  simp only [semanticRows46, Erdos23Certificate89H8Core.pairData46, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup46 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group46.group.evaluate B (degreePrunedRootSource B 6 0x44d) = Erdos23Certificate89H8Core.g46 B := by
  change (EvaluatedRootGroup.prunedPair 0x44d semanticRows46).evaluate B
    (degreePrunedRootSource B 6 0x44d) = _
  exact core_pairScore 0x44d semanticRows46 B _ _ rowsOK46

private def semanticRows47 : List (ℕ × PairScoredRow 25 6 89 89 0xcde) := [
    (791786062059300000000000000, PairScoredRow.ofCut 0xcde 0x3 0x1111111111111010 0x0),
    (173031239816820000000000000, PairScoredRow.ofUpper 0xcde)
  ]

private theorem rowsOK47 : semanticRows47.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData47 := by
  simp only [semanticRows47, Erdos23Certificate89H8Core.pairData47, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup47 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group47.group.evaluate B (degreePrunedRootSource B 6 0xcde) = Erdos23Certificate89H8Core.g47 B := by
  change (EvaluatedRootGroup.prunedPair 0xcde semanticRows47).evaluate B
    (degreePrunedRootSource B 6 0xcde) = _
  exact core_pairScore 0xcde semanticRows47 B _ _ rowsOK47

theorem coreGroup48 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group48.group.evaluate B (degreePrunedRootSource B 3 0x0) = Erdos23Certificate89H8Core.g48 B := by
  have autosOK : Erdos23Certificate89H8Core.autos48 = compactRootLists (matrix 3 0x0) 3 (matrix 3 0x0) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group48.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos48 autosOK

theorem coreGroup49 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group49.group.evaluate B (degreePrunedRootSource B 2 0x0) = Erdos23Certificate89H8Core.g49 B := by
  have autosOK : Erdos23Certificate89H8Core.autos49 = compactRootLists (matrix 2 0x0) 2 (matrix 2 0x0) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group49.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos49 autosOK

private def semanticRows50 : List (ℕ × PairScoredRow 25 6 89 89 0x45e) := [
    (2278142754620040000000000000, PairScoredRow.ofCut 0x45e 0x23 0x1000000011151115 0x0)
  ]

private theorem rowsOK50 : semanticRows50.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData50 := by
  simp only [semanticRows50, Erdos23Certificate89H8Core.pairData50, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup50 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group50.group.evaluate B (degreePrunedRootSource B 6 0x45e) = Erdos23Certificate89H8Core.g50 B := by
  change (EvaluatedRootGroup.prunedPair 0x45e semanticRows50).evaluate B
    (degreePrunedRootSource B 6 0x45e) = _
  exact core_pairScore 0x45e semanticRows50 B _ _ rowsOK50

theorem coreGroup51 (B : AdjMatrix 8) (symmetry : Symmetric B) :
    Erdos23Certificate89H8Group51.group.evaluate B (degreePrunedRootSource B 2 0x1) = Erdos23Certificate89H8Core.g51 B := by
  have autosOK : Erdos23Certificate89H8Core.autos51 = compactRootLists (matrix 2 0x1) 2 (matrix 2 0x1) := by
    decide +kernel
  unfold Erdos23Certificate89H8Group51.group
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symmetry Erdos23Certificate89H8Core.autos51 autosOK

private def semanticRows56 : List (ℕ × PairScoredRow 25 6 89 89 0x44b) := [
    (131210261712684000000000000, PairScoredRow.ofUpper 0x44b)
  ]

private theorem rowsOK56 : semanticRows56.map (fun (w,r) =>
    (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate89H8Core.pairData56 := by
  simp only [semanticRows56, Erdos23Certificate89H8Core.pairData56, List.map_cons, List.map_nil,
    core_cutPair, core_gapPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup56 (B : AdjMatrix 8) :
    Erdos23Certificate89H8Group56.group.evaluate B (degreePrunedRootSource B 6 0x44b) = Erdos23Certificate89H8Core.g56 B := by
  change (EvaluatedRootGroup.prunedPair 0x44b semanticRows56).evaluate B
    (degreePrunedRootSource B 6 0x44b) = _
  exact core_pairScore 0x44b semanticRows56 B _ _ rowsOK56

def block0 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group0.group.evaluate B (degreePrunedRootSource B 0 0x0) + 0

def block1 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group1.group.evaluate B (degreePrunedRootSource B 4 0xc) + 0

theorem coreBlock1 (B : AdjMatrix 8) (symmetry : Symmetric B) : block1 B = Erdos23Certificate89H8Core.b1 B := by
  unfold block1 Erdos23Certificate89H8Core.b1
  rw [coreGroup1 B symmetry]

def block2 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group2.group.evaluate B (degreePrunedRootSource B 6 0x0) + (Erdos23Certificate89H8Group3.group.evaluate B (degreePrunedRootSource B 6 0x4a0) + 0)

theorem coreBlock2 (B : AdjMatrix 8) : block2 B = Erdos23Certificate89H8Core.b2 B := by
  unfold block2 Erdos23Certificate89H8Core.b2
  rw [coreGroup2 B, coreGroup3 B]

def block3 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group4.group.evaluate B (degreePrunedRootSource B 4 0x0) + 0

theorem coreBlock3 (B : AdjMatrix 8) (symmetry : Symmetric B) : block3 B = Erdos23Certificate89H8Core.b3 B := by
  unfold block3 Erdos23Certificate89H8Core.b3
  rw [coreGroup4 B symmetry]

def block4 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group5.group.evaluate B (degreePrunedRootSource B 6 0xce0) + (Erdos23Certificate89H8Group6.group.evaluate B (degreePrunedRootSource B 6 0xdf8) + 0)

theorem coreBlock4 (B : AdjMatrix 8) : block4 B = Erdos23Certificate89H8Core.b4 B := by
  unfold block4 Erdos23Certificate89H8Core.b4
  rw [coreGroup5 B, coreGroup6 B]

def block5 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group7.group.evaluate B (degreePrunedRootSource B 5 0xb) + (Erdos23Certificate89H8Group8.group.evaluate B (degreePrunedRootSource B 5 0xde) + 0)

def block6 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group9.group.evaluate B (degreePrunedRootSource B 6 0xde) + (Erdos23Certificate89H8Group10.group.evaluate B (degreePrunedRootSource B 6 0xcec) + (Erdos23Certificate89H8Group11.group.evaluate B (degreePrunedRootSource B 6 0xc) + (Erdos23Certificate89H8Group12.group.evaluate B (degreePrunedRootSource B 6 0xd78) + (Erdos23Certificate89H8Group13.group.evaluate B (degreePrunedRootSource B 6 0x3) + 0))))

theorem coreBlock6 (B : AdjMatrix 8) : block6 B = Erdos23Certificate89H8Core.b6 B := by
  unfold block6 Erdos23Certificate89H8Core.b6
  rw [coreGroup9 B, coreGroup10 B, coreGroup11 B, coreGroup12 B, coreGroup13 B]

def block7 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group14.group.evaluate B (degreePrunedRootSource B 6 0xd70) + 0

theorem coreBlock7 (B : AdjMatrix 8) : block7 B = Erdos23Certificate89H8Core.b7 B := by
  unfold block7 Erdos23Certificate89H8Core.b7
  rw [coreGroup14 B]

def block8 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group15.group.evaluate B (degreePrunedRootSource B 4 0x1e) + 0

theorem coreBlock8 (B : AdjMatrix 8) (symmetry : Symmetric B) : block8 B = Erdos23Certificate89H8Core.b8 B := by
  unfold block8 Erdos23Certificate89H8Core.b8
  rw [coreGroup15 B symmetry]

def block9 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group16.group.evaluate B (degreePrunedRootSource B 6 0xd) + (Erdos23Certificate89H8Group17.group.evaluate B (degreePrunedRootSource B 6 0x56) + (Erdos23Certificate89H8Group18.group.evaluate B (degreePrunedRootSource B 6 0x455) + (Erdos23Certificate89H8Group19.group.evaluate B (degreePrunedRootSource B 6 0xec) + (Erdos23Certificate89H8Group20.group.evaluate B (degreePrunedRootSource B 6 0x4ad) + 0))))

theorem coreBlock9 (B : AdjMatrix 8) : block9 B = Erdos23Certificate89H8Core.b9 B := by
  unfold block9 Erdos23Certificate89H8Core.b9
  rw [coreGroup16 B, coreGroup17 B, coreGroup18 B, coreGroup19 B, coreGroup20 B]

def block10 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group21.group.evaluate B (degreePrunedRootSource B 4 0xd) + 0

theorem coreBlock10 (B : AdjMatrix 8) (symmetry : Symmetric B) : block10 B = Erdos23Certificate89H8Core.b10 B := by
  unfold block10 Erdos23Certificate89H8Core.b10
  rw [coreGroup21 B symmetry]

def block11 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group22.group.evaluate B (degreePrunedRootSource B 6 0xce2) + (Erdos23Certificate89H8Group23.group.evaluate B (degreePrunedRootSource B 6 0x1) + (Erdos23Certificate89H8Group24.group.evaluate B (degreePrunedRootSource B 6 0xb) + (Erdos23Certificate89H8Group25.group.evaluate B (degreePrunedRootSource B 6 0x454) + (Erdos23Certificate89H8Group26.group.evaluate B (degreePrunedRootSource B 6 0x4de) + 0))))

theorem coreBlock11 (B : AdjMatrix 8) : block11 B = Erdos23Certificate89H8Core.b11 B := by
  unfold block11 Erdos23Certificate89H8Core.b11
  rw [coreGroup22 B, coreGroup23 B, coreGroup24 B, coreGroup25 B, coreGroup26 B]

def block12 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group27.group.evaluate B (degreePrunedRootSource B 6 0x4ac) + (Erdos23Certificate89H8Group28.group.evaluate B (degreePrunedRootSource B 6 0xce6) + 0)

theorem coreBlock12 (B : AdjMatrix 8) : block12 B = Erdos23Certificate89H8Core.b12 B := by
  unfold block12 Erdos23Certificate89H8Core.b12
  rw [coreGroup27 B, coreGroup28 B]

def block13 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group29.group.evaluate B (degreePrunedRootSource B 3 0x3) + 0

theorem coreBlock13 (B : AdjMatrix 8) (symmetry : Symmetric B) : block13 B = Erdos23Certificate89H8Core.b13 B := by
  unfold block13 Erdos23Certificate89H8Core.b13
  rw [coreGroup29 B symmetry]

def block14 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group30.group.evaluate B (degreePrunedRootSource B 4 0x1) + 0

theorem coreBlock14 (B : AdjMatrix 8) (symmetry : Symmetric B) : block14 B = Erdos23Certificate89H8Core.b14 B := by
  unfold block14 Erdos23Certificate89H8Core.b14
  rw [coreGroup30 B symmetry]

def block15 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group31.group.evaluate B (degreePrunedRootSource B 4 0xb) + 0

theorem coreBlock15 (B : AdjMatrix 8) (symmetry : Symmetric B) : block15 B = Erdos23Certificate89H8Core.b15 B := by
  unfold block15 Erdos23Certificate89H8Core.b15
  rw [coreGroup31 B symmetry]

def block16 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group32.group.evaluate B (degreePrunedRootSource B 6 0x4c) + (Erdos23Certificate89H8Group33.group.evaluate B (degreePrunedRootSource B 6 0x44c) + (Erdos23Certificate89H8Group34.group.evaluate B (degreePrunedRootSource B 6 0x1e) + (Erdos23Certificate89H8Group35.group.evaluate B (degreePrunedRootSource B 6 0x4a1) + (Erdos23Certificate89H8Group36.group.evaluate B (degreePrunedRootSource B 6 0x49e) + 0))))

theorem coreBlock16 (B : AdjMatrix 8) : block16 B = Erdos23Certificate89H8Core.b16 B := by
  unfold block16 Erdos23Certificate89H8Core.b16
  rw [coreGroup32 B, coreGroup33 B, coreGroup34 B, coreGroup35 B, coreGroup36 B]

def block17 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group37.group.evaluate B (degreePrunedRootSource B 3 0x1) + 0

theorem coreBlock17 (B : AdjMatrix 8) (symmetry : Symmetric B) : block17 B = Erdos23Certificate89H8Core.b17 B := by
  unfold block17 Erdos23Certificate89H8Core.b17
  rw [coreGroup37 B symmetry]

def block18 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group38.group.evaluate B (degreePrunedRootSource B 6 0x1df8) + (Erdos23Certificate89H8Group39.group.evaluate B (degreePrunedRootSource B 6 0x4ec) + (Erdos23Certificate89H8Group40.group.evaluate B (degreePrunedRootSource B 6 0x4b) + (Erdos23Certificate89H8Group41.group.evaluate B (degreePrunedRootSource B 6 0x456) + (Erdos23Certificate89H8Group42.group.evaluate B (degreePrunedRootSource B 6 0x4a3) + 0))))

theorem coreBlock18 (B : AdjMatrix 8) : block18 B = Erdos23Certificate89H8Core.b18 B := by
  unfold block18 Erdos23Certificate89H8Core.b18
  rw [coreGroup38 B, coreGroup39 B, coreGroup40 B, coreGroup41 B, coreGroup42 B]

def block19 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group43.group.evaluate B (degreePrunedRootSource B 4 0x3) + 0

theorem coreBlock19 (B : AdjMatrix 8) (symmetry : Symmetric B) : block19 B = Erdos23Certificate89H8Core.b19 B := by
  unfold block19 Erdos23Certificate89H8Core.b19
  rw [coreGroup43 B symmetry]

def block20 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group44.group.evaluate B (degreePrunedRootSource B 6 0x5e) + (Erdos23Certificate89H8Group45.group.evaluate B (degreePrunedRootSource B 6 0x4d) + (Erdos23Certificate89H8Group46.group.evaluate B (degreePrunedRootSource B 6 0x44d) + (Erdos23Certificate89H8Group47.group.evaluate B (degreePrunedRootSource B 6 0xcde) + 0)))

theorem coreBlock20 (B : AdjMatrix 8) : block20 B = Erdos23Certificate89H8Core.b20 B := by
  unfold block20 Erdos23Certificate89H8Core.b20
  rw [coreGroup44 B, coreGroup45 B, coreGroup46 B, coreGroup47 B]

def block21 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group48.group.evaluate B (degreePrunedRootSource B 3 0x0) + 0

theorem coreBlock21 (B : AdjMatrix 8) (symmetry : Symmetric B) : block21 B = Erdos23Certificate89H8Core.b21 B := by
  unfold block21 Erdos23Certificate89H8Core.b21
  rw [coreGroup48 B symmetry]

def block22 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group49.group.evaluate B (degreePrunedRootSource B 2 0x0) + 0

theorem coreBlock22 (B : AdjMatrix 8) (symmetry : Symmetric B) : block22 B = Erdos23Certificate89H8Core.b22 B := by
  unfold block22 Erdos23Certificate89H8Core.b22
  rw [coreGroup49 B symmetry]

def block23 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group50.group.evaluate B (degreePrunedRootSource B 6 0x45e) + 0

theorem coreBlock23 (B : AdjMatrix 8) : block23 B = Erdos23Certificate89H8Core.b23 B := by
  unfold block23 Erdos23Certificate89H8Core.b23
  rw [coreGroup50 B]

def block24 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group51.group.evaluate B (degreePrunedRootSource B 2 0x1) + 0

theorem coreBlock24 (B : AdjMatrix 8) (symmetry : Symmetric B) : block24 B = Erdos23Certificate89H8Core.b24 B := by
  unfold block24 Erdos23Certificate89H8Core.b24
  rw [coreGroup51 B symmetry]

def block25 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group52.group.evaluate B (degreePrunedRootSource B 5 0xd) + (Erdos23Certificate89H8Group53.group.evaluate B (degreePrunedRootSource B 3 0x0) + (Erdos23Certificate89H8Group54.group.evaluate B (degreePrunedRootSource B 5 0xc) + (Erdos23Certificate89H8Group55.group.evaluate B (degreePrunedRootSource B 4 0x3) + 0)))

def block26 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group56.group.evaluate B (degreePrunedRootSource B 6 0x44b) + 0

theorem coreBlock26 (B : AdjMatrix 8) : block26 B = Erdos23Certificate89H8Core.b26 B := by
  unfold block26 Erdos23Certificate89H8Core.b26
  rw [coreGroup56 B]

def block27 (B : AdjMatrix 8) : ℤ := Erdos23Certificate89H8Group57.group.evaluate B (degreePrunedRootSource B 5 0x3) + (Erdos23Certificate89H8Group58.group.evaluate B (degreePrunedRootSource B 5 0xec) + (Erdos23Certificate89H8Group59.group.evaluate B (degreePrunedRootSource B 5 0x0) + 0))

private theorem score_unfold (B : AdjMatrix 8) :
    score B = Erdos23Certificate89H8Group0.group.evaluate B (degreePrunedRootSource B 0 0x0) + (Erdos23Certificate89H8Group1.group.evaluate B (degreePrunedRootSource B 4 0xc) + (Erdos23Certificate89H8Group2.group.evaluate B (degreePrunedRootSource B 6 0x0) + (Erdos23Certificate89H8Group3.group.evaluate B (degreePrunedRootSource B 6 0x4a0) + (Erdos23Certificate89H8Group4.group.evaluate B (degreePrunedRootSource B 4 0x0) + (Erdos23Certificate89H8Group5.group.evaluate B (degreePrunedRootSource B 6 0xce0) + (Erdos23Certificate89H8Group6.group.evaluate B (degreePrunedRootSource B 6 0xdf8) + (Erdos23Certificate89H8Group7.group.evaluate B (degreePrunedRootSource B 5 0xb) + (Erdos23Certificate89H8Group8.group.evaluate B (degreePrunedRootSource B 5 0xde) + (Erdos23Certificate89H8Group9.group.evaluate B (degreePrunedRootSource B 6 0xde) + (Erdos23Certificate89H8Group10.group.evaluate B (degreePrunedRootSource B 6 0xcec) + (Erdos23Certificate89H8Group11.group.evaluate B (degreePrunedRootSource B 6 0xc) + (Erdos23Certificate89H8Group12.group.evaluate B (degreePrunedRootSource B 6 0xd78) + (Erdos23Certificate89H8Group13.group.evaluate B (degreePrunedRootSource B 6 0x3) + (Erdos23Certificate89H8Group14.group.evaluate B (degreePrunedRootSource B 6 0xd70) + (Erdos23Certificate89H8Group15.group.evaluate B (degreePrunedRootSource B 4 0x1e) + (Erdos23Certificate89H8Group16.group.evaluate B (degreePrunedRootSource B 6 0xd) + (Erdos23Certificate89H8Group17.group.evaluate B (degreePrunedRootSource B 6 0x56) + (Erdos23Certificate89H8Group18.group.evaluate B (degreePrunedRootSource B 6 0x455) + (Erdos23Certificate89H8Group19.group.evaluate B (degreePrunedRootSource B 6 0xec) + (Erdos23Certificate89H8Group20.group.evaluate B (degreePrunedRootSource B 6 0x4ad) + (Erdos23Certificate89H8Group21.group.evaluate B (degreePrunedRootSource B 4 0xd) + (Erdos23Certificate89H8Group22.group.evaluate B (degreePrunedRootSource B 6 0xce2) + (Erdos23Certificate89H8Group23.group.evaluate B (degreePrunedRootSource B 6 0x1) + (Erdos23Certificate89H8Group24.group.evaluate B (degreePrunedRootSource B 6 0xb) + (Erdos23Certificate89H8Group25.group.evaluate B (degreePrunedRootSource B 6 0x454) + (Erdos23Certificate89H8Group26.group.evaluate B (degreePrunedRootSource B 6 0x4de) + (Erdos23Certificate89H8Group27.group.evaluate B (degreePrunedRootSource B 6 0x4ac) + (Erdos23Certificate89H8Group28.group.evaluate B (degreePrunedRootSource B 6 0xce6) + (Erdos23Certificate89H8Group29.group.evaluate B (degreePrunedRootSource B 3 0x3) + (Erdos23Certificate89H8Group30.group.evaluate B (degreePrunedRootSource B 4 0x1) + (Erdos23Certificate89H8Group31.group.evaluate B (degreePrunedRootSource B 4 0xb) + (Erdos23Certificate89H8Group32.group.evaluate B (degreePrunedRootSource B 6 0x4c) + (Erdos23Certificate89H8Group33.group.evaluate B (degreePrunedRootSource B 6 0x44c) + (Erdos23Certificate89H8Group34.group.evaluate B (degreePrunedRootSource B 6 0x1e) + (Erdos23Certificate89H8Group35.group.evaluate B (degreePrunedRootSource B 6 0x4a1) + (Erdos23Certificate89H8Group36.group.evaluate B (degreePrunedRootSource B 6 0x49e) + (Erdos23Certificate89H8Group37.group.evaluate B (degreePrunedRootSource B 3 0x1) + (Erdos23Certificate89H8Group38.group.evaluate B (degreePrunedRootSource B 6 0x1df8) + (Erdos23Certificate89H8Group39.group.evaluate B (degreePrunedRootSource B 6 0x4ec) + (Erdos23Certificate89H8Group40.group.evaluate B (degreePrunedRootSource B 6 0x4b) + (Erdos23Certificate89H8Group41.group.evaluate B (degreePrunedRootSource B 6 0x456) + (Erdos23Certificate89H8Group42.group.evaluate B (degreePrunedRootSource B 6 0x4a3) + (Erdos23Certificate89H8Group43.group.evaluate B (degreePrunedRootSource B 4 0x3) + (Erdos23Certificate89H8Group44.group.evaluate B (degreePrunedRootSource B 6 0x5e) + (Erdos23Certificate89H8Group45.group.evaluate B (degreePrunedRootSource B 6 0x4d) + (Erdos23Certificate89H8Group46.group.evaluate B (degreePrunedRootSource B 6 0x44d) + (Erdos23Certificate89H8Group47.group.evaluate B (degreePrunedRootSource B 6 0xcde) + (Erdos23Certificate89H8Group48.group.evaluate B (degreePrunedRootSource B 3 0x0) + (Erdos23Certificate89H8Group49.group.evaluate B (degreePrunedRootSource B 2 0x0) + (Erdos23Certificate89H8Group50.group.evaluate B (degreePrunedRootSource B 6 0x45e) + (Erdos23Certificate89H8Group51.group.evaluate B (degreePrunedRootSource B 2 0x1) + (Erdos23Certificate89H8Group52.group.evaluate B (degreePrunedRootSource B 5 0xd) + (Erdos23Certificate89H8Group53.group.evaluate B (degreePrunedRootSource B 3 0x0) + (Erdos23Certificate89H8Group54.group.evaluate B (degreePrunedRootSource B 5 0xc) + (Erdos23Certificate89H8Group55.group.evaluate B (degreePrunedRootSource B 4 0x3) + (Erdos23Certificate89H8Group56.group.evaluate B (degreePrunedRootSource B 6 0x44b) + (Erdos23Certificate89H8Group57.group.evaluate B (degreePrunedRootSource B 5 0x3) + (Erdos23Certificate89H8Group58.group.evaluate B (degreePrunedRootSource B 5 0xec) + (Erdos23Certificate89H8Group59.group.evaluate B (degreePrunedRootSource B 5 0x0) + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := rfl

theorem score_eq_blocks (B : AdjMatrix 8) :
    score B = block0 B + (block1 B + (block2 B + (block3 B + (block4 B + (block5 B + (block6 B + (block7 B + (block8 B + (block9 B + (block10 B + (block11 B + (block12 B + (block13 B + (block14 B + (block15 B + (block16 B + (block17 B + (block18 B + (block19 B + (block20 B + (block21 B + (block22 B + (block23 B + (block24 B + (block25 B + (block26 B + (block27 B + 0))))))))))))))))))))))))))) := by
  rw [score_unfold]
  simp only [block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, add_zero, add_assoc]

end Erdos23Certificate89H8
