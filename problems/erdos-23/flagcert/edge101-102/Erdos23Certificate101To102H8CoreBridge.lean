import Erdos23Certificate101To102H8Score
import Erdos23Certificate101To102H8CoreData
import FlagReplayCorePair
import FlagReplayTaggedOrbit
import FlagReplayCoreTagModels

namespace Erdos23Certificate101To102H8
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erdos23Enumeration Erdos23RegularEight
set_option linter.unusedSimpArgs false

private theorem checkedAutos (k w : ℕ) (xs : List (List (Fin k)))
    (ok : xs = Erd23Core.prunedRoots (Erd23Core.matrix k w) (Erd23Core.matrix k w)) :
    xs = compactRootLists (matrix k w) k (matrix k w) := by
  rw [ok, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

structure RootTagSource (B : AdjMatrix 8) (k : ℕ) (models : List ℕ) where
  tags : List (Erd23Core.RootTag 8)
  verified : Erd23Core.checkFootprintTags B k tags = true
  recognized : Erd23Core.checkTagLabels models tags = true

def rawGroup0 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group0.group.evaluate B (degreePrunedRootSource B 5 0xc)

def rawGroup1 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group1.group.evaluate B (degreePrunedRootSource B 6 0x0)

def semanticRows1 : List (ℕ × PairScoredRow 25 6 101 102 0x0) := [
    (40106725613738784000000000000, PairScoredRow.ofLower 0x0),
    (317194591609360080000000000000, PairScoredRow.ofCut 0x0 0x3f 0x1100111177 0x0)
  ]

theorem rowsOK1 : semanticRows1.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data1 := by
  simp only [semanticRows1, Erdos23Certificate101To102H8Core.data1, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup1 (B : AdjMatrix 8) : rawGroup1 B = Erdos23Certificate101To102H8Core.g1 B := by
  change (EvaluatedRootGroup.prunedPair 0x0 semanticRows1).evaluate B
    (degreePrunedRootSource B 6 0x0) = _
  exact core_pairScore 0x0 semanticRows1 B _ _ rowsOK1

def rawGroup2 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group2.group.evaluate B (degreePrunedRootSource B 6 0x1)

def semanticRows2 : List (ℕ × PairScoredRow 25 6 101 102 0x1) := [
    (1838640959814083040000000000000, PairScoredRow.ofLower 0x1),
    (2688832096616358000000000000000, PairScoredRow.ofCut 0x1 0x0 0x7777777677767660 0x0),
    (857931686258391360000000000000, PairScoredRow.ofCut 0x1 0x3e 0x202022222232323 0x0)
  ]

theorem rowsOK2 : semanticRows2.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data2 := by
  simp only [semanticRows2, Erdos23Certificate101To102H8Core.data2, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup2 (B : AdjMatrix 8) : rawGroup2 B = Erdos23Certificate101To102H8Core.g2 B := by
  change (EvaluatedRootGroup.prunedPair 0x1 semanticRows2).evaluate B
    (degreePrunedRootSource B 6 0x1) = _
  exact core_pairScore 0x1 semanticRows2 B _ _ rowsOK2

theorem tagGroup2 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup2 B = Erdos23Certificate101To102H8Core.tg2 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 6 0x1 Erdos23Certificate101To102H8Core.autos2 Erdos23Certificate101To102H8Core.autOK2
  rw [coreGroup2 B]
  unfold Erdos23Certificate101To102H8Core.tg2 Erdos23Certificate101To102H8Core.g2
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1 Erdos23Certificate101To102H8Core.autos2 auto separate _).symm

def rawGroup3 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group3.group.evaluate B (degreePrunedRootSource B 6 0xc)

def semanticRows3 : List (ℕ × PairScoredRow 25 6 101 102 0xc) := [
    (3473268916617007200000000000000, PairScoredRow.ofLower 0xc),
    (1389336914701612800000000000000, PairScoredRow.ofCut 0xc 0x3f 0x101170117 0x0),
    (2587434782683943808000, PairScoredRow.ofMoment 0xc [(0x13, -35355), (0x15, 35355), (0x1a, 35355), (0x1c, -35355), (0x23, 35355), (0x25, -35355), (0x2a, -35355), (0x2c, 35355)]),
    (4164122126842524000000000000000, PairScoredRow.ofCut 0xc 0x3 0x1537153015301110 0x0),
    (289127377957106304000, PairScoredRow.ofMoment 0xc [(0x10, 61889), (0x11, -4590), (0x12, -4590), (0x13, 16474), (0x14, -4590), (0x15, 16474), (0x18, -4590), (0x1a, 16474), (0x1c, 16474), (0x20, -61889), (0x21, 4590), (0x22, 4590), (0x23, -16474), (0x24, 4590), (0x25, -16474), (0x28, 4590), (0x2a, -16474), (0x2c, -16474)]),
    (18567266985906962400000000000000, PairScoredRow.ofCut 0xc 0x3c 0x8000e000e042f 0x0),
    (9253083976744608000, PairScoredRow.ofMoment 0xc [(0x10, 43591), (0x11, 13468), (0x12, 13468), (0x13, 24363), (0x14, 13468), (0x15, 24363), (0x18, 13468), (0x1a, 24363), (0x1c, 24363), (0x20, -43591), (0x21, -13468), (0x22, -13468), (0x23, -24363), (0x24, -13468), (0x25, -24363), (0x28, -13468), (0x2a, -24363), (0x2c, -24363)]),
    (4407301003259579040000, PairScoredRow.ofMoment 0xc [(0x1, -6839), (0x2, 3176), (0x3, -9503), (0x4, -3176), (0x5, -25980), (0x8, 6839), (0xa, 25980), (0xc, 9503), (0x11, -26082), (0x12, 12111), (0x13, -6926), (0x14, -12111), (0x15, -18934), (0x18, 26082), (0x1a, 18934), (0x1c, 6926), (0x21, -26082), (0x22, 12111), (0x23, -6926), (0x24, -12111), (0x25, -18934), (0x28, 26082), (0x2a, 18934), (0x2c, 6926), (0x31, -37192), (0x32, 17270), (0x33, -1870), (0x34, -17270), (0x35, -5112), (0x38, 37192), (0x3a, 5112), (0x3c, 1870)]),
    (692720990348653728000, PairScoredRow.ofMoment 0xc [(0x0, -36945), (0x1, 24171), (0x2, 24171), (0x3, -7990), (0x4, 24171), (0x5, -7990), (0x8, 24171), (0xa, -7990), (0xc, -7990), (0x10, 27515), (0x11, 15281), (0x12, 15281), (0x13, -10322), (0x14, 15281), (0x15, -10322), (0x18, 15281), (0x1a, -10322), (0x1c, -10322), (0x20, 27515), (0x21, 15281), (0x22, 15281), (0x23, -10322), (0x24, 15281), (0x25, -10322), (0x28, 15281), (0x2a, -10322), (0x2c, -10322), (0x30, 41953), (0x31, -2598), (0x32, -2598), (0x33, 2307), (0x34, -2598), (0x35, 2307), (0x38, -2598), (0x3a, 2307), (0x3c, 2307)]),
    (3886657950404807424000, PairScoredRow.ofMoment 0xc [(0x1, -8361), (0x2, 21258), (0x3, -3121), (0x4, -21258), (0x5, 7167), (0x8, 8361), (0xa, -7167), (0xc, 3121), (0x11, 11458), (0x12, -29131), (0x13, -5112), (0x14, 29131), (0x15, 11741), (0x18, -11458), (0x1a, -11741), (0x1c, 5112), (0x21, 11458), (0x22, -29131), (0x23, -5112), (0x24, 29131), (0x25, 11741), (0x28, -11458), (0x2a, -11741), (0x2c, 5112), (0x31, 13544), (0x32, -34433), (0x33, 11007), (0x34, 34433), (0x35, -25280), (0x38, -13544), (0x3a, 25280), (0x3c, -11007)]),
    (6595124192421412032000, PairScoredRow.ofMoment 0xc [(0x0, 12890), (0x1, -30695), (0x2, -30695), (0x3, -14136), (0x4, -30695), (0x5, -14136), (0x8, -30695), (0xa, -14136), (0xc, -14136), (0x10, -16430), (0x11, -6074), (0x12, -6074), (0x13, 9894), (0x14, -6074), (0x15, 9894), (0x18, -6074), (0x1a, 9894), (0x1c, 9894), (0x20, -16430), (0x21, -6074), (0x22, -6074), (0x23, 9894), (0x24, -6074), (0x25, 9894), (0x28, -6074), (0x2a, 9894), (0x2c, 9894), (0x30, 2221), (0x31, 23667), (0x32, 23667), (0x33, 18722), (0x34, 23667), (0x35, 18722), (0x38, 23667), (0x3a, 18722), (0x3c, 18722)]),
    (3907597397288241888000, PairScoredRow.ofMoment 0xc [(0x0, 29665), (0x1, 28496), (0x2, 28496), (0x3, 7856), (0x4, 28496), (0x5, 7856), (0x8, 28496), (0xa, 7856), (0xc, 7856), (0x10, 7207), (0x11, -226), (0x12, -226), (0x13, -8075), (0x14, -226), (0x15, -8075), (0x18, -226), (0x1a, -8075), (0x1c, -8075), (0x20, 7207), (0x21, -226), (0x22, -226), (0x23, -8075), (0x24, -226), (0x25, -8075), (0x28, -226), (0x2a, -8075), (0x2c, -8075), (0x30, -29074), (0x31, -14336), (0x32, -14336), (0x33, -28860), (0x34, -14336), (0x35, -28860), (0x38, -14336), (0x3a, -28860), (0x3c, -28860)]),
    (561351292550582688000, PairScoredRow.ofMoment 0xc [(0x0, 25644), (0x1, -23616), (0x2, -23616), (0x3, -5351), (0x4, -23616), (0x5, -5351), (0x8, -23616), (0xa, -5351), (0xc, -5351), (0x10, -40744), (0x11, -13114), (0x12, -13114), (0x13, 14276), (0x14, -13114), (0x15, 14276), (0x18, -13114), (0x1a, 14276), (0x1c, 14276), (0x20, -40744), (0x21, -13114), (0x22, -13114), (0x23, 14276), (0x24, -13114), (0x25, 14276), (0x28, -13114), (0x2a, 14276), (0x2c, 14276), (0x30, -10562), (0x31, 9924), (0x32, 9924), (0x33, 6428), (0x34, 9924), (0x35, 6428), (0x38, 9924), (0x3a, 6428), (0x3c, 6428)])
  ]

theorem rowsOK3 : semanticRows3.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data3 := by
  simp only [semanticRows3, Erdos23Certificate101To102H8Core.data3, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup3 (B : AdjMatrix 8) : rawGroup3 B = Erdos23Certificate101To102H8Core.g3 B := by
  change (EvaluatedRootGroup.prunedPair 0xc semanticRows3).evaluate B
    (degreePrunedRootSource B 6 0xc) = _
  exact core_pairScore 0xc semanticRows3 B _ _ rowsOK3

theorem tagGroup3 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup3 B = Erdos23Certificate101To102H8Core.tg3 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xc (by decide +kernel)
  have auto := checkedAutos 6 0xc Erdos23Certificate101To102H8Core.autos3 Erdos23Certificate101To102H8Core.autOK3
  rw [coreGroup3 B]
  unfold Erdos23Certificate101To102H8Core.tg3 Erdos23Certificate101To102H8Core.g3
  exact (core_taggedPairScore_eq B source.tags source.verified 0xc Erdos23Certificate101To102H8Core.autos3 auto separate _).symm

def rawGroup4 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group4.group.evaluate B (degreePrunedRootSource B 6 0x4c)

def semanticRows4 : List (ℕ × PairScoredRow 25 6 101 102 0x4c) := [
    (2351424847480410240000000000000, PairScoredRow.ofLower 0x4c),
    (1696581700506665280000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xc0404042f 0x0),
    (7973426271033115200000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xa0004042f 0x0),
    (15503432781943149120000000000000, PairScoredRow.ofCut 0x4c 0x0 0x1514142a14141428 0x0),
    (20478598817545959552000, PairScoredRow.ofMoment 0x4c [(0x2, 14489), (0x3, 13210), (0x4, -14489), (0x5, -13210), (0xa, 5549), (0xc, -5549), (0x12, 5549), (0x14, -5549), (0x1a, -50000), (0x1c, 50000), (0x22, -33119), (0x23, -11332), (0x24, 33119), (0x25, 11332), (0x2a, 19497), (0x2c, -19497), (0x32, 19497), (0x34, -19497), (0x3a, -8268), (0x3c, 8268)]),
    (7464883177286821440000000000000, PairScoredRow.ofCut 0x4c 0x3 0x1515153015111110 0x0),
    (4189228591026213504000, PairScoredRow.ofMoment 0x4c [(0x2, -31050), (0x3, -30518), (0x4, 31050), (0x5, 30518), (0xa, -17692), (0xc, 17692), (0x12, -17692), (0x14, 17692), (0x1a, 26100), (0x1c, -26100), (0x22, 4822), (0x23, 9779), (0x24, -4822), (0x25, -9779), (0x2a, -23883), (0x2c, 23883), (0x32, -23883), (0x34, 23883), (0x3a, -23188), (0x3c, 23188)]),
    (21918506690624322240000000000000, PairScoredRow.ofCut 0x4c 0x1a 0x1011113f00101032 0x0),
    (1125377257879163520000, PairScoredRow.ofMoment 0x4c [(0x0, 55111), (0x1, -16924), (0x2, 3010), (0x3, -10816), (0x4, 3010), (0x5, -10816), (0x8, 32917), (0xa, 9664), (0xc, 9664), (0x10, 32917), (0x12, 9664), (0x14, 9664), (0x18, 28551), (0x1a, 1421), (0x1c, 1421), (0x20, 8391), (0x21, -1367), (0x22, -3020), (0x23, -33735), (0x24, -3020), (0x25, -33735), (0x28, -7574), (0x2a, -2465), (0x2c, -2465), (0x30, -7574), (0x32, -2465), (0x34, -2465), (0x38, -392), (0x3a, -16713), (0x3c, -16713)]),
    (4278849388242016896000, PairScoredRow.ofMoment 0x4c [(0x2, 15082), (0x3, 2175), (0x4, -15082), (0x5, -2175), (0xa, -25958), (0xc, 25958), (0x12, -25958), (0x14, 25958), (0x1a, 31010), (0x1c, -31010), (0x22, -10562), (0x23, 1083), (0x24, 10562), (0x25, -1083), (0x2a, -21561), (0x2c, 21561), (0x32, -21561), (0x34, 21561), (0x3a, 37631), (0x3c, -37631)]),
    (4193469636965554176000, PairScoredRow.ofMoment 0x4c [(0x0, -15940), (0x1, 28720), (0x2, 12145), (0x3, 21135), (0x4, 12145), (0x5, 21135), (0x8, 12311), (0xa, 3103), (0xc, 3103), (0x10, 12311), (0x12, 3103), (0x14, 3103), (0x18, 11821), (0x1a, -9210), (0x1c, -9210), (0x20, -20893), (0x21, 29208), (0x22, -2036), (0x23, 2418), (0x24, -2036), (0x25, 2418), (0x28, -20622), (0x2a, -27822), (0x2c, -27822), (0x30, -20622), (0x32, -27822), (0x34, -27822), (0x38, -41166), (0x3a, -8081), (0x3c, -8081)]),
    (1867387379500399680000000000000, PairScoredRow.ofCut 0x4c 0x1 0x1515153d15141400 0x0),
    (816958338510682368000, PairScoredRow.ofMoment 0x4c [(0x0, -17253), (0x1, -18105), (0x2, -13069), (0x3, -3701), (0x4, -13069), (0x5, -3701), (0x8, 26982), (0xa, 13385), (0xc, 13385), (0x10, 26982), (0x12, 13385), (0x14, 13385), (0x18, 23192), (0x1a, 15746), (0x1c, 15746), (0x20, -24333), (0x21, -7978), (0x22, -14889), (0x23, -13629), (0x24, -14889), (0x25, -13629), (0x28, -9807), (0x2a, -24686), (0x2c, -24686), (0x30, -9807), (0x32, -24686), (0x34, -24686), (0x38, 21765), (0x3a, 24746), (0x3c, 24746)]),
    (7996486704276559104000, PairScoredRow.ofMoment 0x4c [(0x8, -26406), (0xa, -29084), (0xc, -29084), (0x10, 26406), (0x12, 29084), (0x14, 29084), (0x28, -32956), (0x2a, -27612), (0x2c, -27612), (0x30, 32956), (0x32, 27612), (0x34, 27612)])
  ]

theorem rowsOK4 : semanticRows4.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data4 := by
  simp only [semanticRows4, Erdos23Certificate101To102H8Core.data4, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup4 (B : AdjMatrix 8) : rawGroup4 B = Erdos23Certificate101To102H8Core.g4 B := by
  change (EvaluatedRootGroup.prunedPair 0x4c semanticRows4).evaluate B
    (degreePrunedRootSource B 6 0x4c) = _
  exact core_pairScore 0x4c semanticRows4 B _ _ rowsOK4

theorem tagGroup4 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup4 B = Erdos23Certificate101To102H8Core.tg4 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x4c (by decide +kernel)
  have auto := checkedAutos 6 0x4c Erdos23Certificate101To102H8Core.autos4 Erdos23Certificate101To102H8Core.autOK4
  rw [coreGroup4 B]
  unfold Erdos23Certificate101To102H8Core.tg4 Erdos23Certificate101To102H8Core.g4
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4c Erdos23Certificate101To102H8Core.autos4 auto separate _).symm

def rawGroup5 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group5.group.evaluate B (degreePrunedRootSource B 6 0xd)

def semanticRows5 : List (ℕ × PairScoredRow 25 6 101 102 0xd) := [
    (25818422954040541440000000000000, PairScoredRow.ofLower 0xd),
    (9560207777022878976000, PairScoredRow.ofMoment 0xd [(0x10, -20638), (0x11, -21685), (0x12, -21685), (0x14, -31494), (0x15, -26459), (0x18, -31494), (0x1a, -26459), (0x1c, -15799), (0x20, 20638), (0x21, 21685), (0x22, 21685), (0x24, 31494), (0x25, 26459), (0x28, 31494), (0x2a, 26459), (0x2c, 15799)]),
    (412731011376617472000, PairScoredRow.ofMoment 0xd [(0x0, 44979), (0x1, 25993), (0x2, 25993), (0x4, 9354), (0x5, -12476), (0x8, 9354), (0xa, -12476), (0xc, 18988), (0x10, 8483), (0x11, -9216), (0x12, -9216), (0x14, 10355), (0x15, -7018), (0x18, 10355), (0x1a, -7018), (0x1c, 1656), (0x20, 8483), (0x21, -9216), (0x22, -9216), (0x24, 10355), (0x25, -7018), (0x28, 10355), (0x2a, -7018), (0x2c, 1656), (0x30, 14056), (0x31, -12859), (0x32, -12859), (0x34, 119), (0x35, -16352), (0x38, 119), (0x3a, -16352), (0x3c, -60005)]),
    (115326864109328256000, PairScoredRow.ofMoment 0xd [(0x1, -16199), (0x2, 16199), (0x4, 480), (0x5, -2276), (0x8, -480), (0xa, 2276), (0x11, 7822), (0x12, -7822), (0x14, 24904), (0x15, 32860), (0x18, -24904), (0x1a, -32860), (0x21, 7822), (0x22, -7822), (0x24, 24904), (0x25, 32860), (0x28, -24904), (0x2a, -32860), (0x31, -11292), (0x32, 11292), (0x34, -3149), (0x35, -32748), (0x38, 3149), (0x3a, 32748)]),
    (1252744986634251264000, PairScoredRow.ofMoment 0xd [(0x0, -39283), (0x1, -25507), (0x2, -25507), (0x4, -12442), (0x5, 10969), (0x8, -12442), (0xa, 10969), (0xc, 10179), (0x10, -7087), (0x11, -2511), (0x12, -2511), (0x14, 4114), (0x15, 7608), (0x18, 4114), (0x1a, 7608), (0x1c, 6661), (0x20, -7087), (0x21, -2511), (0x22, -2511), (0x24, 4114), (0x25, 7608), (0x28, 4114), (0x2a, 7608), (0x2c, 6661), (0x30, -49772), (0x31, -6242), (0x32, -6242), (0x34, 7330), (0x35, 23014), (0x38, 7330), (0x3a, 23014), (0x3c, 47604)]),
    (2560363681666589568000, PairScoredRow.ofMoment 0xd [(0x0, 36170), (0x1, 29184), (0x2, 29184), (0x4, 8561), (0x5, 9381), (0x8, 8561), (0xa, 9381), (0xc, 13230), (0x10, -7054), (0x11, -7915), (0x12, -7915), (0x14, 6901), (0x15, -3744), (0x18, 6901), (0x1a, -3744), (0x1c, 2938), (0x20, -7054), (0x21, -7915), (0x22, -7915), (0x24, 6901), (0x25, -3744), (0x28, 6901), (0x2a, -3744), (0x2c, 2938), (0x30, -13157), (0x31, -13385), (0x32, -13385), (0x34, -21071), (0x35, -25463), (0x38, -21071), (0x3a, -25463), (0x3c, -56221)]),
    (9708813741874262400000, PairScoredRow.ofMoment 0xd [(0x1, -15253), (0x2, 15253), (0x4, -4635), (0x5, 2000), (0x8, 4635), (0xa, -2000), (0x11, 11361), (0x12, -11361), (0x14, 31018), (0x15, 27692), (0x18, -31018), (0x1a, -27692), (0x21, 11361), (0x22, -11361), (0x24, 31018), (0x25, 27692), (0x28, -31018), (0x2a, -27692), (0x31, -5144), (0x32, 5144), (0x34, 18033), (0x35, -25964), (0x38, -18033), (0x3a, 25964)])
  ]

theorem rowsOK5 : semanticRows5.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data5 := by
  simp only [semanticRows5, Erdos23Certificate101To102H8Core.data5, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup5 (B : AdjMatrix 8) : rawGroup5 B = Erdos23Certificate101To102H8Core.g5 B := by
  change (EvaluatedRootGroup.prunedPair 0xd semanticRows5).evaluate B
    (degreePrunedRootSource B 6 0xd) = _
  exact core_pairScore 0xd semanticRows5 B _ _ rowsOK5

theorem tagGroup5 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup5 B = Erdos23Certificate101To102H8Core.tg5 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xd (by decide +kernel)
  have auto := checkedAutos 6 0xd Erdos23Certificate101To102H8Core.autos5 Erdos23Certificate101To102H8Core.autOK5
  rw [coreGroup5 B]
  unfold Erdos23Certificate101To102H8Core.tg5 Erdos23Certificate101To102H8Core.g5
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd Erdos23Certificate101To102H8Core.autos5 auto separate _).symm

def rawGroup6 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group6.group.evaluate B (degreePrunedRootSource B 6 0x4d)

def semanticRows6 : List (ℕ × PairScoredRow 25 6 101 102 0x4d) := [
    (22615024075428153600000000000000, PairScoredRow.ofLower 0x4d),
    (26778867395749983360000000000000, PairScoredRow.ofCut 0x4d 0x1 0x1515153515141410 0x0),
    (4410895245711736320000000000000, PairScoredRow.ofCut 0x4d 0x1c 0x404043700040406 0x0)
  ]

theorem rowsOK6 : semanticRows6.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data6 := by
  simp only [semanticRows6, Erdos23Certificate101To102H8Core.data6, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup6 (B : AdjMatrix 8) : rawGroup6 B = Erdos23Certificate101To102H8Core.g6 B := by
  change (EvaluatedRootGroup.prunedPair 0x4d semanticRows6).evaluate B
    (degreePrunedRootSource B 6 0x4d) = _
  exact core_pairScore 0x4d semanticRows6 B _ _ rowsOK6

theorem tagGroup6 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup6 B = Erdos23Certificate101To102H8Core.tg6 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x4d (by decide +kernel)
  have auto := checkedAutos 6 0x4d Erdos23Certificate101To102H8Core.autos6 Erdos23Certificate101To102H8Core.autOK6
  rw [coreGroup6 B]
  unfold Erdos23Certificate101To102H8Core.tg6 Erdos23Certificate101To102H8Core.g6
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4d Erdos23Certificate101To102H8Core.autos6 auto separate _).symm

def rawGroup7 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group7.group.evaluate B (degreePrunedRootSource B 6 0x56)

def semanticRows7 : List (ℕ × PairScoredRow 25 6 101 102 0x56) := [
    (6808866108120679680000000000000, PairScoredRow.ofLower 0x56),
    (1036164341717632512000, PairScoredRow.ofMoment 0x56 [(0x1, -17595), (0x2, 17595), (0x8, 3874), (0x9, 7336), (0xc, -33052), (0x10, -3874), (0x12, -7336), (0x14, 33052), (0x21, 18169), (0x22, -18169), (0x28, 19655), (0x29, -26922), (0x2c, 45693), (0x30, -19655), (0x32, 26922), (0x34, -45693)]),
    (3163620281233370112000, PairScoredRow.ofMoment 0x56 [(0x0, 27520), (0x1, 16231), (0x2, 16231), (0x3, -5139), (0x4, 693), (0x8, -8744), (0x9, -21961), (0xc, 23034), (0x10, -8744), (0x12, -21961), (0x14, 23034), (0x18, 51129), (0x1c, -14532), (0x20, -1416), (0x21, 4797), (0x22, 4797), (0x23, -13841), (0x24, 3339), (0x28, -7185), (0x29, 4623), (0x2c, 23135), (0x30, -7185), (0x32, 4623), (0x34, 23135), (0x38, 3899), (0x3c, -46930)]),
    (5099067490806229248000, PairScoredRow.ofMoment 0x56 [(0x0, -8200), (0x1, 8143), (0x2, 8143), (0x3, -35827), (0x4, -20955), (0x8, -1327), (0x9, -4997), (0xc, 33736), (0x10, -1327), (0x12, -4997), (0x14, 33736), (0x18, 8765), (0x1c, 6504), (0x20, 27965), (0x21, -12278), (0x22, -12278), (0x23, -8590), (0x24, 53584), (0x28, -18812), (0x29, 5305), (0x2c, 13922), (0x30, -18812), (0x32, 5305), (0x34, 13922), (0x38, 16529), (0x3c, -13233)]),
    (385233591247287552000, PairScoredRow.ofMoment 0x56 [(0x0, 23284), (0x1, 18070), (0x2, 18070), (0x3, 19571), (0x4, -29879), (0x8, -11391), (0x9, -9262), (0xc, 7505), (0x10, -11391), (0x12, -9262), (0x14, 7505), (0x18, -9531), (0x1c, -1815), (0x20, -14596), (0x21, 11935), (0x22, 11935), (0x23, -6891), (0x24, 29951), (0x28, -15060), (0x29, 16681), (0x2c, -4833), (0x30, -15060), (0x32, 16681), (0x34, -4833), (0x38, 29462), (0x3c, -59362)]),
    (4773315594007699200000, PairScoredRow.ofMoment 0x56 [(0x0, -16736), (0x1, -5636), (0x2, -5636), (0x3, 10865), (0x4, -19513), (0x8, -12330), (0x9, -17937), (0xc, 27305), (0x10, -12330), (0x12, -17937), (0x14, 27305), (0x18, -4267), (0x1c, 10258), (0x20, 4116), (0x21, 14597), (0x22, 14597), (0x23, -2563), (0x24, 31836), (0x28, -38554), (0x29, 26839), (0x2c, 5033), (0x30, -38554), (0x32, 26839), (0x34, 5033), (0x38, 3709), (0x3c, -25580)]),
    (5734997987072884992000, PairScoredRow.ofMoment 0x56 [(0x0, -85), (0x1, 26308), (0x2, 26308), (0x3, -21303), (0x4, -6661), (0x8, -8057), (0x9, 3444), (0xc, 5541), (0x10, -8057), (0x12, 3444), (0x14, 5541), (0x18, 6201), (0x1c, -53730), (0x20, 37596), (0x21, 3474), (0x22, 3474), (0x23, 38310), (0x24, 2239), (0x28, -11717), (0x29, -19819), (0x2c, 20044), (0x30, -11717), (0x32, -19819), (0x34, 20044), (0x38, 8406), (0x3c, -11519)]),
    (3512208314091907584000, PairScoredRow.ofMoment 0x56 [(0x0, -5629), (0x1, 7234), (0x2, 7234), (0x3, -13905), (0x4, -14826), (0x8, 24706), (0x9, 27855), (0xc, 21403), (0x10, 24706), (0x12, 27855), (0x14, 21403), (0x18, -3831), (0x1c, 8427), (0x20, -2899), (0x21, -23866), (0x22, -23866), (0x23, -15613), (0x24, 14421), (0x28, -26208), (0x29, -21436), (0x2c, -24709), (0x30, -26208), (0x32, -21436), (0x34, -24709), (0x38, 20574), (0x3c, 11817)])
  ]

theorem rowsOK7 : semanticRows7.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data7 := by
  simp only [semanticRows7, Erdos23Certificate101To102H8Core.data7, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup7 (B : AdjMatrix 8) : rawGroup7 B = Erdos23Certificate101To102H8Core.g7 B := by
  change (EvaluatedRootGroup.prunedPair 0x56 semanticRows7).evaluate B
    (degreePrunedRootSource B 6 0x56) = _
  exact core_pairScore 0x56 semanticRows7 B _ _ rowsOK7

theorem tagGroup7 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup7 B = Erdos23Certificate101To102H8Core.tg7 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x56 (by decide +kernel)
  have auto := checkedAutos 6 0x56 Erdos23Certificate101To102H8Core.autos7 Erdos23Certificate101To102H8Core.autOK7
  rw [coreGroup7 B]
  unfold Erdos23Certificate101To102H8Core.tg7 Erdos23Certificate101To102H8Core.g7
  exact (core_taggedPairScore_eq B source.tags source.verified 0x56 Erdos23Certificate101To102H8Core.autos7 auto separate _).symm

def rawGroup8 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group8.group.evaluate B (degreePrunedRootSource B 6 0x454)

def semanticRows8 : List (ℕ × PairScoredRow 25 6 101 102 0x454) := [
    (1942107527046456000000000000000, PairScoredRow.ofLower 0x454),
    (26537222601504324864000, PairScoredRow.ofMoment 0x454 [(0x4, -22697), (0x5, -35684), (0x8, 22697), (0x9, 35684), (0x10, -5812), (0x12, -9138), (0x14, -46355), (0x18, 27455), (0x1c, -3435), (0x20, 5812), (0x22, 9138), (0x24, -27455), (0x28, 46355), (0x2c, 3435), (0x34, -13412), (0x38, 13412)]),
    (2044402066296063936000, PairScoredRow.ofMoment 0x454 [(0x1, -38658), (0x2, 38658), (0x4, -18576), (0x5, -3156), (0x8, -18576), (0x9, -3156), (0xc, -36659), (0xd, -33452), (0x10, 18576), (0x12, 3156), (0x1c, 12895), (0x20, 18576), (0x22, 3156), (0x2c, 12895), (0x30, 36659), (0x32, 33452), (0x34, -12895), (0x38, -12895)]),
    (8836846043540961600000000000000, PairScoredRow.ofCut 0x454 0xd 0x11500050005000d 0x0),
    (838176169172747328000, PairScoredRow.ofMoment 0x454 [(0x0, -3852), (0x1, 31326), (0x2, 31326), (0x3, 60295), (0x4, -24802), (0x5, -15264), (0x8, -24802), (0x9, -15264), (0xc, -7858), (0xd, 239), (0x10, -24802), (0x12, -15264), (0x14, -4207), (0x18, -4207), (0x1c, -8401), (0x20, -24802), (0x22, -15264), (0x24, -4207), (0x28, -4207), (0x2c, -8401), (0x30, -7858), (0x32, 239), (0x34, -8401), (0x38, -8401), (0x3c, -22757)]),
    (1005920951735323008000, PairScoredRow.ofMoment 0x454 [(0x1, 21873), (0x2, -21873), (0x4, -7016), (0x5, 20917), (0x8, -7016), (0x9, 20917), (0xc, 26540), (0xd, 48625), (0x10, 7016), (0x12, -20917), (0x1c, -15482), (0x20, 7016), (0x22, -20917), (0x2c, -15482), (0x30, -26540), (0x32, -48625), (0x34, 15482), (0x38, 15482)]),
    (10502641634552020800000000000000, PairScoredRow.ofCut 0x454 0x0 0x1114111411142228 0x0),
    (2064266992279666944000, PairScoredRow.ofMoment 0x454 [(0x0, 23095), (0x1, -4880), (0x2, -4880), (0x3, -20319), (0x4, 35397), (0x5, -7017), (0x8, 35397), (0x9, -7017), (0xc, -36036), (0xd, 5087), (0x10, 35397), (0x12, -7017), (0x14, 3202), (0x18, 3202), (0x1c, 538), (0x20, 35397), (0x22, -7017), (0x24, 3202), (0x28, 3202), (0x2c, 538), (0x30, -36036), (0x32, 5087), (0x34, 538), (0x38, 538), (0x3c, -33263)]),
    (5544390492607871520000000000000, PairScoredRow.ofCut 0x454 0x3 0x1115111511151110 0x0),
    (2973066727029759360000, PairScoredRow.ofMoment 0x454 [(0x1, 21107), (0x2, -21107), (0x4, -692), (0x5, 17427), (0x8, -692), (0x9, 17427), (0xc, 1166), (0xd, -44212), (0x10, 692), (0x12, -17427), (0x1c, 31544), (0x20, 692), (0x22, -17427), (0x2c, 31544), (0x30, -1166), (0x32, 44212), (0x34, -31544), (0x38, -31544)]),
    (793747604204267328000, PairScoredRow.ofMoment 0x454 [(0x0, 21397), (0x1, 35280), (0x2, 35280), (0x3, 33562), (0x4, 4144), (0x5, 2779), (0x8, 4144), (0x9, 2779), (0xc, -31930), (0xd, -2241), (0x10, 4144), (0x12, 2779), (0x14, -4092), (0x18, -4092), (0x1c, -8581), (0x20, 4144), (0x22, 2779), (0x24, -4092), (0x28, -4092), (0x2c, -8581), (0x30, -31930), (0x32, -2241), (0x34, -8581), (0x38, -8581), (0x3c, -58448)]),
    (1501717982036291712000, PairScoredRow.ofMoment 0x454 [(0x1, 36141), (0x2, -36141), (0x4, -20026), (0x5, -1044), (0x8, -20026), (0x9, -1044), (0xc, -34962), (0xd, -36418), (0x10, 20026), (0x12, 1044), (0x1c, -13056), (0x20, 20026), (0x22, 1044), (0x2c, -13056), (0x30, 34962), (0x32, 36418), (0x34, 13056), (0x38, 13056)]),
    (3546562594235855040000, PairScoredRow.ofMoment 0x454 [(0x1, 37493), (0x2, -37493), (0x4, 565), (0x5, 20897), (0x8, 565), (0x9, 20897), (0xc, -6031), (0xd, 49281), (0x10, -565), (0x12, -20897), (0x1c, -11299), (0x20, -565), (0x22, -20897), (0x2c, -11299), (0x30, 6031), (0x32, -49281), (0x34, 11299), (0x38, 11299)]),
    (3645393445164106944000, PairScoredRow.ofMoment 0x454 [(0x0, 43078), (0x1, 17988), (0x2, 17988), (0x3, -23874), (0x4, 28086), (0x5, -380), (0x8, 28086), (0x9, -380), (0xc, -27670), (0xd, -20346), (0x10, 28086), (0x12, -380), (0x14, 8576), (0x18, 8576), (0x1c, 15854), (0x20, 28086), (0x22, -380), (0x24, 8576), (0x28, 8576), (0x2c, 15854), (0x30, -27670), (0x32, -20346), (0x34, 15854), (0x38, 15854), (0x3c, -10608)]),
    (491223709099525248000, PairScoredRow.ofMoment 0x454 [(0x0, 42040), (0x1, 18327), (0x2, 18327), (0x3, -5329), (0x4, 14697), (0x5, -22174), (0x8, 14697), (0x9, -22174), (0xc, -27613), (0xd, 4317), (0x10, 14697), (0x12, -22174), (0x14, 6573), (0x18, 6573), (0x1c, 8709), (0x20, 14697), (0x22, -22174), (0x24, 6573), (0x28, 6573), (0x2c, 8709), (0x30, -27613), (0x32, 4317), (0x34, 8709), (0x38, 8709), (0x3c, -51608)])
  ]

theorem rowsOK8 : semanticRows8.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data8 := by
  simp only [semanticRows8, Erdos23Certificate101To102H8Core.data8, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup8 (B : AdjMatrix 8) : rawGroup8 B = Erdos23Certificate101To102H8Core.g8 B := by
  change (EvaluatedRootGroup.prunedPair 0x454 semanticRows8).evaluate B
    (degreePrunedRootSource B 6 0x454) = _
  exact core_pairScore 0x454 semanticRows8 B _ _ rowsOK8

theorem tagGroup8 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup8 B = Erdos23Certificate101To102H8Core.tg8 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x454 (by decide +kernel)
  have auto := checkedAutos 6 0x454 Erdos23Certificate101To102H8Core.autos8 Erdos23Certificate101To102H8Core.autOK8
  rw [coreGroup8 B]
  unfold Erdos23Certificate101To102H8Core.tg8 Erdos23Certificate101To102H8Core.g8
  exact (core_taggedPairScore_eq B source.tags source.verified 0x454 Erdos23Certificate101To102H8Core.autos8 auto separate _).symm

def rawGroup9 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group9.group.evaluate B (degreePrunedRootSource B 6 0x4a0)

def semanticRows9 : List (ℕ × PairScoredRow 25 6 101 102 0x4a0) := [
    (6375150771454745280000000000000, PairScoredRow.ofLower 0x4a0),
    (2639887192553776704000, PairScoredRow.ofMoment 0x4a0 [(0x7, -35355), (0xb, 35355), (0x15, 35355), (0x19, -35355), (0x26, 35355), (0x2a, -35355), (0x34, -35355), (0x38, 35355)]),
    (5248592171717989248000, PairScoredRow.ofMoment 0x4a0 [(0x3, 6286), (0x5, 21443), (0x6, -32506), (0x7, 2631), (0x9, -21443), (0xa, 32506), (0xb, -9556), (0x11, -6286), (0x14, 32506), (0x15, -26252), (0x18, -32506), (0x19, 33177), (0x22, -6286), (0x24, -21443), (0x26, 33177), (0x28, 21443), (0x2a, -26252), (0x30, 6286), (0x34, -9556), (0x38, 2631)]),
    (131675464964869056000, PairScoredRow.ofMoment 0x4a0 [(0x0, -60891), (0x1, -20886), (0x2, -20886), (0x3, 13436), (0x4, -20886), (0x5, 13436), (0x6, 13436), (0x7, 13731), (0x8, -20886), (0x9, 13436), (0xa, 13436), (0xb, 13731), (0x10, -20886), (0x11, 13436), (0x14, 13436), (0x15, 13731), (0x18, 13436), (0x19, 13731), (0x20, -20886), (0x22, 13436), (0x24, 13436), (0x26, 13731), (0x28, 13436), (0x2a, 13731), (0x30, 13436), (0x34, 13731), (0x38, 13731)]),
    (10482831223325445600000, PairScoredRow.ofMoment 0x4a0 [(0x1, 31410), (0x2, -3796), (0x3, 13501), (0x4, -21733), (0x5, 4731), (0x6, -12481), (0x7, 3526), (0x8, 21733), (0x9, 25981), (0xa, 8769), (0xb, 29584), (0x10, 3796), (0x11, 17212), (0x14, -8769), (0x15, 8077), (0x18, 12481), (0x19, 34135), (0x20, -31410), (0x22, -17212), (0x24, -25981), (0x26, -34135), (0x28, -4731), (0x2a, -8077), (0x30, -13501), (0x34, -29584), (0x38, -3526)]),
    (1299207496455769824000, PairScoredRow.ofMoment 0x4a0 [(0x3, 20866), (0x5, -23070), (0x6, -35650), (0x7, 9148), (0x9, 23070), (0xa, 35650), (0xb, -19233), (0x11, -20866), (0x14, 35650), (0x15, 2002), (0x18, -35650), (0x19, 8083), (0x22, -20866), (0x24, 23070), (0x26, 8083), (0x28, -23070), (0x2a, 2002), (0x30, 20866), (0x34, -19233), (0x38, 9148)]),
    (548415913827595968000, PairScoredRow.ofMoment 0x4a0 [(0x0, -16440), (0x1, 5541), (0x2, 5541), (0x3, -23806), (0x4, 5541), (0x5, -23806), (0x6, -23806), (0x7, 18523), (0x8, 5541), (0x9, -23806), (0xa, -23806), (0xb, 18523), (0x10, 5541), (0x11, -23806), (0x14, -23806), (0x15, 18523), (0x18, -23806), (0x19, 18523), (0x20, 5541), (0x22, -23806), (0x24, -23806), (0x26, 18523), (0x28, -23806), (0x2a, 18523), (0x30, -23806), (0x34, 18523), (0x38, 18523)]),
    (583043743315291104000, PairScoredRow.ofMoment 0x4a0 [(0x0, 33022), (0x1, 15930), (0x2, 15930), (0x3, -24506), (0x4, 15930), (0x5, -24506), (0x6, -24506), (0x7, 4748), (0x8, 15930), (0x9, -24506), (0xa, -24506), (0xb, 4748), (0x10, 15930), (0x11, -24506), (0x14, -24506), (0x15, 4748), (0x18, -24506), (0x19, 4748), (0x20, 15930), (0x22, -24506), (0x24, -24506), (0x26, 4748), (0x28, -24506), (0x2a, 4748), (0x30, -24506), (0x34, 4748), (0x38, 4748)]),
    (4798071904462840080000000000000, PairScoredRow.ofCut 0x4a0 0xa 0x1110050023300b0 0x0),
    (5074057566276519744000, PairScoredRow.ofMoment 0x4a0 [(0x0, -72016), (0x1, -13114), (0x2, -13114), (0x3, -1018), (0x4, -13114), (0x5, -1018), (0x6, -1018), (0x7, 21707), (0x8, -13114), (0x9, -1018), (0xa, -1018), (0xb, 21707), (0x10, -13114), (0x11, -1018), (0x14, -1018), (0x15, 21707), (0x18, -1018), (0x19, 21707), (0x20, -13114), (0x22, -1018), (0x24, -1018), (0x26, 21707), (0x28, -1018), (0x2a, 21707), (0x30, -1018), (0x34, 21707), (0x38, 21707)])
  ]

theorem rowsOK9 : semanticRows9.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data9 := by
  simp only [semanticRows9, Erdos23Certificate101To102H8Core.data9, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup9 (B : AdjMatrix 8) : rawGroup9 B = Erdos23Certificate101To102H8Core.g9 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a0 semanticRows9).evaluate B
    (degreePrunedRootSource B 6 0x4a0) = _
  exact core_pairScore 0x4a0 semanticRows9 B _ _ rowsOK9

theorem tagGroup9 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup9 B = Erdos23Certificate101To102H8Core.tg9 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x4a0 (by decide +kernel)
  have auto := checkedAutos 6 0x4a0 Erdos23Certificate101To102H8Core.autos9 Erdos23Certificate101To102H8Core.autOK9
  rw [coreGroup9 B]
  unfold Erdos23Certificate101To102H8Core.tg9 Erdos23Certificate101To102H8Core.g9
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a0 Erdos23Certificate101To102H8Core.autos9 auto separate _).symm

def rawGroup10 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group10.group.evaluate B (degreePrunedRootSource B 6 0x4a1)

def semanticRows10 : List (ℕ × PairScoredRow 25 6 101 102 0x4a1) := [
    (54517827056551689600000000000000, PairScoredRow.ofLower 0x4a1),
    (14967674415876454272000, PairScoredRow.ofMoment 0x4a1 [(0x5, 30399), (0x6, -30399), (0x9, -30399), (0xa, 30399), (0x14, -2443), (0x15, -39622), (0x18, 2443), (0x19, 39622), (0x24, 2443), (0x26, 39622), (0x28, -2443), (0x2a, -39622)]),
    (3569833065247739136000, PairScoredRow.ofMoment 0x4a1 [(0x4, 9225), (0x5, -36368), (0x6, -36368), (0x8, -9225), (0x9, 36368), (0xa, 36368), (0x14, 12257), (0x15, 29013), (0x18, -12257), (0x19, -29013), (0x24, 12257), (0x26, 29013), (0x28, -12257), (0x2a, -29013), (0x34, -16902), (0x38, 16902)]),
    (1772974524583785600000, PairScoredRow.ofMoment 0x4a1 [(0x1, 13729), (0x2, -13729), (0x5, -26883), (0x6, 26883), (0x9, -26883), (0xa, 26883), (0x10, -8287), (0x11, -28932), (0x14, -9263), (0x15, -33829), (0x18, -9263), (0x19, -33829), (0x20, 8287), (0x22, 28932), (0x24, 9263), (0x26, 33829), (0x28, 9263), (0x2a, 33829)]),
    (2067265176551600256000, PairScoredRow.ofMoment 0x4a1 [(0x0, 10073), (0x1, 18190), (0x2, 18190), (0x4, 24705), (0x5, -12179), (0x6, -12179), (0x8, 24705), (0x9, -12179), (0xa, -12179), (0x10, 20750), (0x11, -32027), (0x14, 20976), (0x15, -8740), (0x18, 20976), (0x19, -8740), (0x20, 20750), (0x22, -32027), (0x24, 20976), (0x26, -8740), (0x28, 20976), (0x2a, -8740), (0x30, 48973), (0x34, -4810), (0x38, -4810)]),
    (4636933963857740160000000000000, PairScoredRow.ofCut 0x4a1 0x19 0x11055500000055 0x0),
    (793563012256202496000, PairScoredRow.ofMoment 0x4a1 [(0x0, -56258), (0x1, 27955), (0x2, 27955), (0x4, -15683), (0x5, 3406), (0x6, 3406), (0x8, -15683), (0x9, 3406), (0xa, 3406), (0x10, 29682), (0x11, -7523), (0x14, -7479), (0x15, 10675), (0x18, -7479), (0x19, 10675), (0x20, 29682), (0x22, -7523), (0x24, -7479), (0x26, 10675), (0x28, -7479), (0x2a, 10675), (0x30, 38905), (0x34, -18239), (0x38, -18239)]),
    (1708081471570142592000, PairScoredRow.ofMoment 0x4a1 [(0x4, 10436), (0x5, 37850), (0x6, 37850), (0x8, -10436), (0x9, -37850), (0xa, -37850), (0x14, 7524), (0x15, -22298), (0x18, -7524), (0x19, 22298), (0x24, 7524), (0x26, -22298), (0x28, -7524), (0x2a, 22298), (0x34, 30302), (0x38, -30302)]),
    (38592147973490141184000, PairScoredRow.ofMoment 0x4a1 [(0x1, -13694), (0x2, 13694), (0x5, -14576), (0x6, 14576), (0x9, -14576), (0xa, 14576), (0x10, -12713), (0x11, -13401), (0x14, -26833), (0x15, -36099), (0x18, -26833), (0x19, -36099), (0x20, 12713), (0x22, 13401), (0x24, 26833), (0x26, 36099), (0x28, 26833), (0x2a, 36099)]),
    (3266086323686376960000000000000, PairScoredRow.ofCut 0x4a1 0x35 0x40501000747 0x0),
    (4323885661186439040000, PairScoredRow.ofMoment 0x4a1 [(0x0, 6596), (0x1, 36666), (0x2, 36666), (0x4, 27333), (0x5, 603), (0x6, 603), (0x8, 27333), (0x9, 603), (0xa, 603), (0x10, 38168), (0x11, -18733), (0x14, -9509), (0x15, -13259), (0x18, -9509), (0x19, -13259), (0x20, 38168), (0x22, -18733), (0x24, -9509), (0x26, -13259), (0x28, -9509), (0x2a, -13259), (0x30, 21888), (0x34, -17502), (0x38, -17502)]),
    (1249302402897462144000, PairScoredRow.ofMoment 0x4a1 [(0x1, -44157), (0x2, 44157), (0x5, -30033), (0x6, 30033), (0x9, -30033), (0xa, 30033), (0x10, 10806), (0x11, -4047), (0x14, 17413), (0x15, -15915), (0x18, 17413), (0x19, -15915), (0x20, -10806), (0x22, 4047), (0x24, -17413), (0x26, 15915), (0x28, -17413), (0x2a, 15915)]),
    (860243613827076864000, PairScoredRow.ofMoment 0x4a1 [(0x1, -54036), (0x2, 54036), (0x5, 8370), (0x6, -8370), (0x9, 8370), (0xa, -8370), (0x10, 25982), (0x11, 29205), (0x14, -12148), (0x15, 7641), (0x18, -12148), (0x19, 7641), (0x20, -25982), (0x22, -29205), (0x24, 12148), (0x26, -7641), (0x28, 12148), (0x2a, -7641)]),
    (8756844953356684800000, PairScoredRow.ofMoment 0x4a1 [(0x0, 66694), (0x1, 1975), (0x2, 1975), (0x4, 8280), (0x5, 1115), (0x6, 1115), (0x8, 8280), (0x9, 1115), (0xa, 1115), (0x10, -36168), (0x11, 15058), (0x14, 15044), (0x15, -13949), (0x18, 15044), (0x19, -13949), (0x20, -36168), (0x22, 15058), (0x24, 15044), (0x26, -13949), (0x28, 15044), (0x2a, -13949), (0x30, -22491), (0x34, -8456), (0x38, -8456)]),
    (3863654148338595072000, PairScoredRow.ofMoment 0x4a1 [(0x0, 4366), (0x1, -35498), (0x2, -35498), (0x4, -35854), (0x5, -14179), (0x6, -14179), (0x8, -35854), (0x9, -14179), (0xa, -14179), (0x10, -10833), (0x11, 27301), (0x14, -2758), (0x15, 9288), (0x18, -2758), (0x19, 9288), (0x20, -10833), (0x22, 27301), (0x24, -2758), (0x26, 9288), (0x28, -2758), (0x2a, 9288), (0x30, -5059), (0x34, 31297), (0x38, 31297)]),
    (3050631213255166464000, PairScoredRow.ofMoment 0x4a1 [(0x4, -13388), (0x5, 23196), (0x6, 23196), (0x8, 13388), (0x9, -23196), (0xa, -23196), (0x14, 9460), (0x15, -42151), (0x18, -9460), (0x19, 42151), (0x24, 9460), (0x26, -42151), (0x28, -9460), (0x2a, 42151), (0x34, 3490), (0x38, -3490)]),
    (8602255172148865920000, PairScoredRow.ofMoment 0x4a1 [(0x0, -13047), (0x1, 47390), (0x2, 47390), (0x4, 10640), (0x5, 12227), (0x6, 12227), (0x8, 10640), (0x9, 12227), (0xa, 12227), (0x10, 24776), (0x11, -3171), (0x14, -17070), (0x15, -4072), (0x18, -17070), (0x19, -4072), (0x20, 24776), (0x22, -3171), (0x24, -17070), (0x26, -4072), (0x28, -17070), (0x2a, -4072), (0x30, -11517), (0x34, -30835), (0x38, -30835)]),
    (2749630799251607040000, PairScoredRow.ofMoment 0x4a1 [(0x1, -18965), (0x2, 18965), (0x5, 4113), (0x6, -4113), (0x9, 4113), (0xa, -4113), (0x10, -15165), (0x11, 46279), (0x14, -27281), (0x15, -19317), (0x18, -27281), (0x19, -19317), (0x20, 15165), (0x22, -46279), (0x24, 27281), (0x26, 19317), (0x28, 27281), (0x2a, 19317)]),
    (3729779801368701696000, PairScoredRow.ofMoment 0x4a1 [(0x0, 45215), (0x1, 7500), (0x2, 7500), (0x4, 32388), (0x5, 3474), (0x6, 3474), (0x8, 32388), (0x9, 3474), (0xa, 3474), (0x10, -9069), (0x11, 14392), (0x14, 19294), (0x15, -17786), (0x18, 19294), (0x19, -17786), (0x20, -9069), (0x22, 14392), (0x24, 19294), (0x26, -17786), (0x28, 19294), (0x2a, -17786), (0x30, -48614), (0x34, -461), (0x38, -461)])
  ]

theorem rowsOK10 : semanticRows10.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data10 := by
  simp only [semanticRows10, Erdos23Certificate101To102H8Core.data10, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup10 (B : AdjMatrix 8) : rawGroup10 B = Erdos23Certificate101To102H8Core.g10 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a1 semanticRows10).evaluate B
    (degreePrunedRootSource B 6 0x4a1) = _
  exact core_pairScore 0x4a1 semanticRows10 B _ _ rowsOK10

theorem tagGroup10 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup10 B = Erdos23Certificate101To102H8Core.tg10 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x4a1 (by decide +kernel)
  have auto := checkedAutos 6 0x4a1 Erdos23Certificate101To102H8Core.autos10 Erdos23Certificate101To102H8Core.autOK10
  rw [coreGroup10 B]
  unfold Erdos23Certificate101To102H8Core.tg10 Erdos23Certificate101To102H8Core.g10
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a1 Erdos23Certificate101To102H8Core.autos10 auto separate _).symm

def rawGroup11 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group11.group.evaluate B (degreePrunedRootSource B 6 0x4ac)

def semanticRows11 : List (ℕ × PairScoredRow 25 6 101 102 0x4ac) := [
    (2188425751066114560000000000000, PairScoredRow.ofLower 0x4ac),
    (6560173455744142080000, PairScoredRow.ofMoment 0x4ac [(0x1, -7873), (0x2, 7873), (0x4, 37967), (0x5, 1994), (0x8, -37967), (0xa, -1994), (0x10, -5572), (0x11, -34713), (0x14, 32636), (0x15, -12667), (0x18, -17806), (0x20, 5572), (0x22, 34713), (0x24, 17806), (0x28, -32636), (0x2a, 12667), (0x34, 26719), (0x38, -26719)]),
    (3741144408786951936000, PairScoredRow.ofMoment 0x4ac [(0x0, 14347), (0x1, 25297), (0x2, 25297), (0x3, -5653), (0x4, 17572), (0x5, 6556), (0x8, 17572), (0xa, 6556), (0x10, 46583), (0x11, -11921), (0x14, 13974), (0x15, 2175), (0x18, 8939), (0x20, 46583), (0x22, -11921), (0x24, 8939), (0x28, 13974), (0x2a, 2175), (0x30, 13045), (0x34, -34818), (0x38, -34818)]),
    (7634602978252588800000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x110051101310110 0x0),
    (4267975584359773440000, PairScoredRow.ofMoment 0x4ac [(0x0, -47361), (0x1, -27545), (0x2, -27545), (0x3, -8755), (0x4, -9030), (0x5, 13260), (0x8, -9030), (0xa, 13260), (0x10, -6150), (0x11, -11334), (0x14, -34390), (0x15, 17290), (0x18, -2128), (0x20, -6150), (0x22, -11334), (0x24, -2128), (0x28, -34390), (0x2a, 17290), (0x30, 14382), (0x34, 32683), (0x38, 32683)]),
    (391165768034705664000, PairScoredRow.ofMoment 0x4ac [(0x1, 26617), (0x2, -26617), (0x4, 20444), (0x5, 1134), (0x8, -20444), (0xa, -1134), (0x10, -23211), (0x11, 26337), (0x14, 7193), (0x15, -23573), (0x18, 4257), (0x20, 23211), (0x22, -26337), (0x24, -4257), (0x28, -7193), (0x2a, 23573), (0x34, 44882), (0x38, -44882)]),
    (2490018914480283648000, PairScoredRow.ofMoment 0x4ac [(0x1, 18410), (0x2, -18410), (0x4, 17097), (0x5, -37706), (0x8, -17097), (0xa, 37706), (0x10, -168), (0x11, 4464), (0x14, 43971), (0x15, 16216), (0x18, 17447), (0x20, 168), (0x22, -4464), (0x24, -17447), (0x28, -43971), (0x2a, -16216), (0x34, -20645), (0x38, 20645)]),
    (992186029565660160000, PairScoredRow.ofMoment 0x4ac [(0x1, -49318), (0x2, 49318), (0x4, -2967), (0x5, 7600), (0x8, 2967), (0xa, -7600), (0x10, 16032), (0x11, 20529), (0x14, 26149), (0x15, 7550), (0x18, 22140), (0x20, -16032), (0x22, -20529), (0x24, -22140), (0x28, -26149), (0x2a, -7550), (0x34, 24326), (0x38, -24326)]),
    (5463469588859783424000, PairScoredRow.ofMoment 0x4ac [(0x0, -38922), (0x1, -32781), (0x2, -32781), (0x3, -10938), (0x4, 1950), (0x5, 25167), (0x8, 1950), (0xa, 25167), (0x10, -8827), (0x11, -22805), (0x14, -11788), (0x15, 33021), (0x18, -3719), (0x20, -8827), (0x22, -22805), (0x24, -3719), (0x28, -11788), (0x2a, 33021), (0x30, 34211), (0x34, 6680), (0x38, 6680)]),
    (915023636080114176000, PairScoredRow.ofMoment 0x4ac [(0x1, 13734), (0x2, -13734), (0x4, 7756), (0x5, -20180), (0x8, -7756), (0xa, 20180), (0x10, 4474), (0x11, -35285), (0x14, -2930), (0x15, 23529), (0x18, -11389), (0x20, -4474), (0x22, 35285), (0x24, 11389), (0x28, 2930), (0x2a, -23529), (0x34, -48857), (0x38, 48857)]),
    (4027711693324644864000, PairScoredRow.ofMoment 0x4ac [(0x0, 41136), (0x1, 2878), (0x2, 2878), (0x3, 3954), (0x4, -234), (0x5, -28785), (0x8, -234), (0xa, -28785), (0x10, -5939), (0x11, 25717), (0x14, 33322), (0x15, -24169), (0x18, 7446), (0x20, -5939), (0x22, 25717), (0x24, 7446), (0x28, 33322), (0x2a, -24169), (0x30, -39494), (0x34, -9096), (0x38, -9096)]),
    (14122384652181915648000, PairScoredRow.ofMoment 0x4ac [(0x0, -43294), (0x1, -10867), (0x2, -10867), (0x3, -17408), (0x4, 17168), (0x5, 24452), (0x8, 17168), (0xa, 24452), (0x10, -20180), (0x11, -31751), (0x14, -28739), (0x15, 16571), (0x18, 5002), (0x20, -20180), (0x22, -31751), (0x24, 5002), (0x28, -28739), (0x2a, 16571), (0x30, 9793), (0x34, 17654), (0x38, 17654)]),
    (4725593868362653440000, PairScoredRow.ofMoment 0x4ac [(0x1, 8679), (0x2, -8679), (0x4, 37740), (0x5, -34449), (0x8, -37740), (0xa, 34449), (0x10, -24414), (0x11, -24020), (0x14, 30540), (0x15, -4639), (0x18, 10102), (0x20, 24414), (0x22, 24020), (0x24, -10102), (0x28, -30540), (0x2a, 4639), (0x34, -9190), (0x38, 9190)]),
    (1258104900741841152000, PairScoredRow.ofMoment 0x4ac [(0x1, -683), (0x2, 683), (0x4, -24032), (0x5, -22205), (0x8, 24032), (0xa, 22205), (0x10, -22142), (0x11, -20170), (0x14, -34238), (0x15, -36999), (0x18, -15076), (0x20, 22142), (0x22, 20170), (0x24, 15076), (0x28, 34238), (0x2a, 36999), (0x34, -16228), (0x38, 16228)]),
    (3996198353664228096000, PairScoredRow.ofMoment 0x4ac [(0x1, -10508), (0x2, 10508), (0x4, 20599), (0x5, 7348), (0x8, -20599), (0xa, -7348), (0x10, -12922), (0x11, 10464), (0x14, -8808), (0x15, -34437), (0x18, 9561), (0x20, 12922), (0x22, -10464), (0x24, -9561), (0x28, 8808), (0x2a, 34437), (0x34, 52724), (0x38, -52724)]),
    (572241867911239680000, PairScoredRow.ofMoment 0x4ac [(0x0, 3152), (0x1, 23277), (0x2, 23277), (0x3, 16813), (0x4, 18490), (0x5, 12335), (0x8, 18490), (0xa, 12335), (0x10, 26651), (0x11, -17411), (0x14, -19955), (0x15, 8239), (0x18, 4448), (0x20, 26651), (0x22, -17411), (0x24, 4448), (0x28, -19955), (0x2a, 8239), (0x30, -35661), (0x34, -41021), (0x38, -41021)])
  ]

theorem rowsOK11 : semanticRows11.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data11 := by
  simp only [semanticRows11, Erdos23Certificate101To102H8Core.data11, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup11 (B : AdjMatrix 8) : rawGroup11 B = Erdos23Certificate101To102H8Core.g11 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ac semanticRows11).evaluate B
    (degreePrunedRootSource B 6 0x4ac) = _
  exact core_pairScore 0x4ac semanticRows11 B _ _ rowsOK11

theorem tagGroup11 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup11 B = Erdos23Certificate101To102H8Core.tg11 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x4ac (by decide +kernel)
  have auto := checkedAutos 6 0x4ac Erdos23Certificate101To102H8Core.autos11 Erdos23Certificate101To102H8Core.autOK11
  rw [coreGroup11 B]
  unfold Erdos23Certificate101To102H8Core.tg11 Erdos23Certificate101To102H8Core.g11
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ac Erdos23Certificate101To102H8Core.autos11 auto separate _).symm

def rawGroup12 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group12.group.evaluate B (degreePrunedRootSource B 6 0xec)

def semanticRows12 : List (ℕ × PairScoredRow 25 6 101 102 0xec) := [
    (5409926509885261056000000000000, PairScoredRow.ofLower 0xec),
    (868413292816927334400, PairScoredRow.ofMoment 0xec [(0x1, 31643), (0x2, 9165), (0x3, 32260), (0x4, 10392), (0x5, 33230), (0x8, -25979), (0xa, -13292), (0x10, -25221), (0x14, -11723), (0x18, -40475), (0x21, 14765), (0x22, 4277), (0x23, 26921), (0x24, 4849), (0x25, 27730), (0x28, -12122), (0x2a, -11092), (0x30, -11769), (0x34, -9783), (0x38, -33776)])
  ]

theorem rowsOK12 : semanticRows12.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data12 := by
  simp only [semanticRows12, Erdos23Certificate101To102H8Core.data12, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup12 (B : AdjMatrix 8) : rawGroup12 B = Erdos23Certificate101To102H8Core.g12 B := by
  change (EvaluatedRootGroup.prunedPair 0xec semanticRows12).evaluate B
    (degreePrunedRootSource B 6 0xec) = _
  exact core_pairScore 0xec semanticRows12 B _ _ rowsOK12

theorem tagGroup12 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup12 B = Erdos23Certificate101To102H8Core.tg12 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xec (by decide +kernel)
  have auto := checkedAutos 6 0xec Erdos23Certificate101To102H8Core.autos12 Erdos23Certificate101To102H8Core.autOK12
  rw [coreGroup12 B]
  unfold Erdos23Certificate101To102H8Core.tg12 Erdos23Certificate101To102H8Core.g12
  exact (core_taggedPairScore_eq B source.tags source.verified 0xec Erdos23Certificate101To102H8Core.autos12 auto separate _).symm

def rawGroup13 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group13.group.evaluate B (degreePrunedRootSource B 6 0x4ad)

def semanticRows13 : List (ℕ × PairScoredRow 25 6 101 102 0x4ad) := [
    (11884318706948244480000000000000, PairScoredRow.ofLower 0x4ad),
    (17333665524054190080000000000000, PairScoredRow.ofCut 0x4ad 0x3 0x111051101310110 0x0),
    (18161221973584314240000000000000, PairScoredRow.ofCut 0x4ad 0x2a 0x10000001330033 0x0),
    (2214604346031044352000, PairScoredRow.ofMoment 0x4ad [(0x1, -20810), (0x2, 20810), (0x4, -21976), (0x5, -34579), (0x8, 21976), (0xa, 34579), (0x10, 1863), (0x11, -13706), (0x14, -14316), (0x15, -42887), (0x18, 22572), (0x20, -1863), (0x22, 13706), (0x24, -22572), (0x28, 14316), (0x2a, 42887), (0x34, -11971), (0x38, 11971)])
  ]

theorem rowsOK13 : semanticRows13.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data13 := by
  simp only [semanticRows13, Erdos23Certificate101To102H8Core.data13, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup13 (B : AdjMatrix 8) : rawGroup13 B = Erdos23Certificate101To102H8Core.g13 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ad semanticRows13).evaluate B
    (degreePrunedRootSource B 6 0x4ad) = _
  exact core_pairScore 0x4ad semanticRows13 B _ _ rowsOK13

theorem tagGroup13 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup13 B = Erdos23Certificate101To102H8Core.tg13 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x4ad (by decide +kernel)
  have auto := checkedAutos 6 0x4ad Erdos23Certificate101To102H8Core.autos13 Erdos23Certificate101To102H8Core.autOK13
  rw [coreGroup13 B]
  unfold Erdos23Certificate101To102H8Core.tg13 Erdos23Certificate101To102H8Core.g13
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ad Erdos23Certificate101To102H8Core.autos13 auto separate _).symm

def rawGroup14 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group14.group.evaluate B (degreePrunedRootSource B 6 0xce0)

def semanticRows14 : List (ℕ × PairScoredRow 25 6 101 102 0xce0) := [
    (5667711018919155360000000000000, PairScoredRow.ofLower 0xce0),
    (1312185813306961824000, PairScoredRow.ofMoment 0xce0 [(0x4, -64371), (0x5, -5577), (0x6, -5577), (0x7, 19131), (0x8, 64371), (0x9, 5577), (0xa, 5577), (0xb, -19131), (0x14, -5577), (0x18, 5577), (0x24, -5577), (0x28, 5577), (0x34, 19131), (0x38, -19131)]),
    (1198748094054299712000, PairScoredRow.ofMoment 0xce0 [(0x1, -6930), (0x2, -6930), (0x3, -63985), (0x5, -9363), (0x6, -9363), (0x7, -15152), (0x9, -9363), (0xa, -9363), (0xb, -15152), (0x10, 6930), (0x14, 9363), (0x18, 9363), (0x20, 6930), (0x24, 9363), (0x28, 9363), (0x30, 63985), (0x34, 15152), (0x38, 15152)]),
    (7830244448629218000000000000000, PairScoredRow.ofCut 0xce0 0x7 0x111010101010f00 0x0),
    (4234880286989241120000000000000, PairScoredRow.ofCut 0xce0 0x34 0xf8f 0x0),
    (3095400175011166176000, PairScoredRow.ofMoment 0xce0 [(0x1, 57959), (0x2, -57959), (0x5, 27011), (0x6, -27011), (0x9, 27011), (0xa, -27011), (0x10, 11251), (0x14, 5243), (0x18, 5243), (0x20, -11251), (0x24, -5243), (0x28, -5243)]),
    (1495908424836324576000, PairScoredRow.ofMoment 0xce0 [(0x1, 3008), (0x2, 3008), (0x3, 40063), (0x5, 17611), (0x6, 17611), (0x7, 32682), (0x9, 17611), (0xa, 17611), (0xb, 32682), (0x10, -3008), (0x14, -17611), (0x18, -17611), (0x20, -3008), (0x24, -17611), (0x28, -17611), (0x30, -40063), (0x34, -32682), (0x38, -32682)]),
    (539556825454260768000, PairScoredRow.ofMoment 0xce0 [(0x5, 19833), (0x6, 19833), (0x7, 41392), (0x9, -19833), (0xa, -19833), (0xb, -41392), (0x14, -19833), (0x18, 19833), (0x24, -19833), (0x28, 19833), (0x34, -41392), (0x38, 41392)]),
    (757268402947255584000, PairScoredRow.ofMoment 0xce0 [(0x0, 50039), (0x1, 29955), (0x2, 29955), (0x3, 6958), (0x4, -27541), (0x5, 6126), (0x6, 6126), (0x7, -22321), (0x8, -27541), (0x9, 6126), (0xa, 6126), (0xb, -22321), (0x10, 29955), (0x14, 6126), (0x18, 6126), (0x20, 29955), (0x24, 6126), (0x28, 6126), (0x30, 6958), (0x34, -22321), (0x38, -22321)]),
    (122576662872195840000, PairScoredRow.ofMoment 0xce0 [(0x4, 14101), (0x5, 18240), (0x6, 18240), (0x7, -41656), (0x8, -14101), (0x9, -18240), (0xa, -18240), (0xb, 41656), (0x14, 18240), (0x18, -18240), (0x24, 18240), (0x28, -18240), (0x34, -41656), (0x38, 41656)]),
    (1687892977185018912000, PairScoredRow.ofMoment 0xce0 [(0x4, 13510), (0x5, -4633), (0x6, -4633), (0x7, 48640), (0x8, -13510), (0x9, 4633), (0xa, 4633), (0xb, -48640), (0x14, -4633), (0x18, 4633), (0x24, -4633), (0x28, 4633), (0x34, 48640), (0x38, -48640)]),
    (755747076204667008000, PairScoredRow.ofMoment 0xce0 [(0x0, -57163), (0x1, -26463), (0x2, -26463), (0x3, 15513), (0x4, 24844), (0x5, -9871), (0x6, -9871), (0x7, 18947), (0x8, 24844), (0x9, -9871), (0xa, -9871), (0xb, 18947), (0x10, -26463), (0x14, -9871), (0x18, -9871), (0x20, -26463), (0x24, -9871), (0x28, -9871), (0x30, 15513), (0x34, 18947), (0x38, 18947)]),
    (1636081677333933984000, PairScoredRow.ofMoment 0xce0 [(0x0, 58585), (0x1, 19572), (0x2, 19572), (0x3, -31206), (0x4, 10646), (0x5, 9798), (0x6, 9798), (0x7, -22876), (0x8, 10646), (0x9, 9798), (0xa, 9798), (0xb, -22876), (0x10, 19572), (0x14, 9798), (0x18, 9798), (0x20, 19572), (0x24, 9798), (0x28, 9798), (0x30, -31206), (0x34, -22876), (0x38, -22876)])
  ]

theorem rowsOK14 : semanticRows14.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data14 := by
  simp only [semanticRows14, Erdos23Certificate101To102H8Core.data14, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup14 (B : AdjMatrix 8) : rawGroup14 B = Erdos23Certificate101To102H8Core.g14 B := by
  change (EvaluatedRootGroup.prunedPair 0xce0 semanticRows14).evaluate B
    (degreePrunedRootSource B 6 0xce0) = _
  exact core_pairScore 0xce0 semanticRows14 B _ _ rowsOK14

theorem tagGroup14 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup14 B = Erdos23Certificate101To102H8Core.tg14 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xce0 (by decide +kernel)
  have auto := checkedAutos 6 0xce0 Erdos23Certificate101To102H8Core.autos14 Erdos23Certificate101To102H8Core.autOK14
  rw [coreGroup14 B]
  unfold Erdos23Certificate101To102H8Core.tg14 Erdos23Certificate101To102H8Core.g14
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce0 Erdos23Certificate101To102H8Core.autos14 auto separate _).symm

def rawGroup15 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group15.group.evaluate B (degreePrunedRootSource B 6 0x1df8)

def semanticRows15 : List (ℕ × PairScoredRow 25 6 101 102 0x1df8) := [
    (2859169021956878400000000000000, PairScoredRow.ofUpper 0x1df8),
    (2831766091001860320000000000000, PairScoredRow.ofCut 0x1df8 0x38 0xfe 0x1),
    (77757666702408000000, PairScoredRow.ofMoment 0x1df8 [(0x1, -26057), (0x2, -26057), (0x3, 27179), (0x4, -26057), (0x5, 27179), (0x6, 27179), (0x7, -27331), (0x8, 26057), (0x10, 26057), (0x18, -27179), (0x20, 26057), (0x28, -27179), (0x30, -27179), (0x38, 27331)])
  ]

theorem rowsOK15 : semanticRows15.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data15 := by
  simp only [semanticRows15, Erdos23Certificate101To102H8Core.data15, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup15 (B : AdjMatrix 8) : rawGroup15 B = Erdos23Certificate101To102H8Core.g15 B := by
  change (EvaluatedRootGroup.prunedPair 0x1df8 semanticRows15).evaluate B
    (degreePrunedRootSource B 6 0x1df8) = _
  exact core_pairScore 0x1df8 semanticRows15 B _ _ rowsOK15

theorem tagGroup15 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup15 B = Erdos23Certificate101To102H8Core.tg15 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x1df8 (by decide +kernel)
  have auto := checkedAutos 6 0x1df8 Erdos23Certificate101To102H8Core.autos15 Erdos23Certificate101To102H8Core.autOK15
  rw [coreGroup15 B]
  unfold Erdos23Certificate101To102H8Core.tg15 Erdos23Certificate101To102H8Core.g15
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1df8 Erdos23Certificate101To102H8Core.autos15 auto separate _).symm

def rawGroup16 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group16.group.evaluate B (degreePrunedRootSource B 6 0x44b)

def semanticRows16 : List (ℕ × PairScoredRow 25 6 101 102 0x44b) := [
    (538074084764528928000000000000, PairScoredRow.ofCut 0x44b 0x1 0x5555555455545440 0x0)
  ]

theorem rowsOK16 : semanticRows16.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data16 := by
  simp only [semanticRows16, Erdos23Certificate101To102H8Core.data16, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup16 (B : AdjMatrix 8) : rawGroup16 B = Erdos23Certificate101To102H8Core.g16 B := by
  change (EvaluatedRootGroup.prunedPair 0x44b semanticRows16).evaluate B
    (degreePrunedRootSource B 6 0x44b) = _
  exact core_pairScore 0x44b semanticRows16 B _ _ rowsOK16

theorem tagGroup16 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup16 B = Erdos23Certificate101To102H8Core.tg16 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x44b (by decide +kernel)
  have auto := checkedAutos 6 0x44b Erdos23Certificate101To102H8Core.autos16 Erdos23Certificate101To102H8Core.autOK16
  rw [coreGroup16 B]
  unfold Erdos23Certificate101To102H8Core.tg16 Erdos23Certificate101To102H8Core.g16
  exact (core_taggedPairScore_eq B source.tags source.verified 0x44b Erdos23Certificate101To102H8Core.autos16 auto separate _).symm

def rawGroup17 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group17.group.evaluate B (degreePrunedRootSource B 6 0x4a3)

def semanticRows17 : List (ℕ × PairScoredRow 25 6 101 102 0x4a3) := [
    (29652335442189250560000000000000, PairScoredRow.ofCut 0x4a3 0x1 0x111055403110540 0x0),
    (13606521259303969920000000000000, PairScoredRow.ofCut 0x4a3 0x34 0x40402000746 0x0),
    (157540163107928832000, PairScoredRow.ofMoment 0x4a3 [(0x0, -563), (0x1, 828), (0x2, 9024), (0x4, 9024), (0x6, 35309), (0x8, -17140), (0x9, -5337), (0xa, -18146), (0x10, -17140), (0x11, -5337), (0x14, -18146), (0x18, -30146), (0x19, -30584), (0x20, 14715), (0x22, 41974), (0x24, 41974), (0x26, 11234), (0x28, -14047), (0x2a, 15818), (0x30, -14047), (0x34, 15818), (0x38, -26090)])
  ]

theorem rowsOK17 : semanticRows17.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data17 := by
  simp only [semanticRows17, Erdos23Certificate101To102H8Core.data17, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup17 (B : AdjMatrix 8) : rawGroup17 B = Erdos23Certificate101To102H8Core.g17 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a3 semanticRows17).evaluate B
    (degreePrunedRootSource B 6 0x4a3) = _
  exact core_pairScore 0x4a3 semanticRows17 B _ _ rowsOK17

theorem tagGroup17 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup17 B = Erdos23Certificate101To102H8Core.tg17 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x4a3 (by decide +kernel)
  have auto := checkedAutos 6 0x4a3 Erdos23Certificate101To102H8Core.autos17 Erdos23Certificate101To102H8Core.autOK17
  rw [coreGroup17 B]
  unfold Erdos23Certificate101To102H8Core.tg17 Erdos23Certificate101To102H8Core.g17
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a3 Erdos23Certificate101To102H8Core.autos17 auto separate _).symm

def rawGroup18 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group18.group.evaluate B (degreePrunedRootSource B 3 0x0)

theorem coreGroup18 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup18 B = Erdos23Certificate101To102H8Core.g18 B := by
  have auto := checkedAutos 3 0x0 Erdos23Certificate101To102H8Core.autos18 Erdos23Certificate101To102H8Core.autOK18
  unfold rawGroup18 Erdos23Certificate101To102H8Group18.group Erdos23Certificate101To102H8Core.g18 Erdos23Certificate101To102H8Core.coefficient18
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup18 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate101To102H8Tags.models3) : rawGroup18 B = Erdos23Certificate101To102H8Core.tg18 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models3 Erdos23Certificate101To102H8Tags.modelSeparation3
    source.tags source.recognized 0x0 (by decide +kernel)
  have auto := checkedAutos 3 0x0 Erdos23Certificate101To102H8Core.autos18 Erdos23Certificate101To102H8Core.autOK18
  rw [coreGroup18 B symm]
  unfold Erdos23Certificate101To102H8Core.tg18 Erdos23Certificate101To102H8Core.g18
  trans fastOrbitBlock 25 B (matrix 3 0x0) (listAveragedTwo (matrix 3 0x0) Erdos23Certificate101To102H8Core.coefficient18)
  · exact core_orbitGram 25 B (matrix 3 0x0) Erdos23Certificate101To102H8Core.autos18 auto Erdos23Certificate101To102H8Core.coefficient18
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x0 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x0) Erdos23Certificate101To102H8Core.autos18 auto, listAveragedTwo_eq]

def rawGroup19 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group19.group.evaluate B (degreePrunedRootSource B 4 0xb)

theorem coreGroup19 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup19 B = Erdos23Certificate101To102H8Core.g19 B := by
  have auto := checkedAutos 4 0xb Erdos23Certificate101To102H8Core.autos19 Erdos23Certificate101To102H8Core.autOK19
  unfold rawGroup19 Erdos23Certificate101To102H8Group19.group Erdos23Certificate101To102H8Core.g19 Erdos23Certificate101To102H8Core.coefficient19
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup19 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate101To102H8Tags.models4) : rawGroup19 B = Erdos23Certificate101To102H8Core.tg19 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models4 Erdos23Certificate101To102H8Tags.modelSeparation4
    source.tags source.recognized 0xb (by decide +kernel)
  have auto := checkedAutos 4 0xb Erdos23Certificate101To102H8Core.autos19 Erdos23Certificate101To102H8Core.autOK19
  rw [coreGroup19 B symm]
  unfold Erdos23Certificate101To102H8Core.tg19 Erdos23Certificate101To102H8Core.g19
  trans fastOrbitBlock 25 B (matrix 4 0xb) (listAveragedTwo (matrix 4 0xb) Erdos23Certificate101To102H8Core.coefficient19)
  · exact core_orbitGram 25 B (matrix 4 0xb) Erdos23Certificate101To102H8Core.autos19 auto Erdos23Certificate101To102H8Core.coefficient19
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xb symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xb) Erdos23Certificate101To102H8Core.autos19 auto, listAveragedTwo_eq]

def rawGroup20 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group20.group.evaluate B (degreePrunedRootSource B 4 0xc)

theorem coreGroup20 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup20 B = Erdos23Certificate101To102H8Core.g20 B := by
  have auto := checkedAutos 4 0xc Erdos23Certificate101To102H8Core.autos20 Erdos23Certificate101To102H8Core.autOK20
  unfold rawGroup20 Erdos23Certificate101To102H8Group20.group Erdos23Certificate101To102H8Core.g20 Erdos23Certificate101To102H8Core.coefficient20
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup20 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate101To102H8Tags.models4) : rawGroup20 B = Erdos23Certificate101To102H8Core.tg20 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models4 Erdos23Certificate101To102H8Tags.modelSeparation4
    source.tags source.recognized 0xc (by decide +kernel)
  have auto := checkedAutos 4 0xc Erdos23Certificate101To102H8Core.autos20 Erdos23Certificate101To102H8Core.autOK20
  rw [coreGroup20 B symm]
  unfold Erdos23Certificate101To102H8Core.tg20 Erdos23Certificate101To102H8Core.g20
  trans fastOrbitBlock 25 B (matrix 4 0xc) (listAveragedTwo (matrix 4 0xc) Erdos23Certificate101To102H8Core.coefficient20)
  · exact core_orbitGram 25 B (matrix 4 0xc) Erdos23Certificate101To102H8Core.autos20 auto Erdos23Certificate101To102H8Core.coefficient20
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xc symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xc) Erdos23Certificate101To102H8Core.autos20 auto, listAveragedTwo_eq]

def rawGroup21 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group21.group.evaluate B (degreePrunedRootSource B 6 0x455)

def semanticRows21 : List (ℕ × PairScoredRow 25 6 101 102 0x455) := [
    (20388754007684647200000000000000, PairScoredRow.ofCut 0x455 0x3 0x1115111111113110 0x0)
  ]

theorem rowsOK21 : semanticRows21.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data21 := by
  simp only [semanticRows21, Erdos23Certificate101To102H8Core.data21, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup21 (B : AdjMatrix 8) : rawGroup21 B = Erdos23Certificate101To102H8Core.g21 B := by
  change (EvaluatedRootGroup.prunedPair 0x455 semanticRows21).evaluate B
    (degreePrunedRootSource B 6 0x455) = _
  exact core_pairScore 0x455 semanticRows21 B _ _ rowsOK21

theorem tagGroup21 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup21 B = Erdos23Certificate101To102H8Core.tg21 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x455 (by decide +kernel)
  have auto := checkedAutos 6 0x455 Erdos23Certificate101To102H8Core.autos21 Erdos23Certificate101To102H8Core.autOK21
  rw [coreGroup21 B]
  unfold Erdos23Certificate101To102H8Core.tg21 Erdos23Certificate101To102H8Core.g21
  exact (core_taggedPairScore_eq B source.tags source.verified 0x455 Erdos23Certificate101To102H8Core.autos21 auto separate _).symm

def rawGroup22 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group22.group.evaluate B (degreePrunedRootSource B 6 0xd78)

def semanticRows22 : List (ℕ × PairScoredRow 25 6 101 102 0xd78) := [
    (9208304373270119040000000000000, PairScoredRow.ofCut 0xd78 0x9 0x1010011000500d4 0x0),
    (292669371116115840000, PairScoredRow.ofMoment 0xd78 [(0x0, -32956), (0x1, 5291), (0x2, -7013), (0x3, -24544), (0x4, -7013), (0x5, -24544), (0x6, -31562), (0x7, 44191), (0x8, 5291), (0x10, -7013), (0x12, 13294), (0x18, -24544), (0x20, -7013), (0x24, 13294), (0x28, -24544), (0x30, -31562), (0x38, 44191)]),
    (6896768914108047744000, PairScoredRow.ofMoment 0xd78 [(0x1, -16926), (0x2, 27794), (0x3, 2415), (0x4, 27794), (0x5, 2415), (0x6, 45303), (0x7, 33234), (0x8, 16926), (0x10, -27794), (0x18, -2415), (0x20, -27794), (0x28, -2415), (0x30, -45303), (0x38, -33234)]),
    (4367572086202706304000, PairScoredRow.ofMoment 0xd78 [(0x1, -38443), (0x2, 8041), (0x3, -32852), (0x4, 8041), (0x5, -32852), (0x6, 4805), (0x7, -34804), (0x8, 38443), (0x10, -8041), (0x18, 32852), (0x20, -8041), (0x28, 32852), (0x30, -4805), (0x38, 34804)])
  ]

theorem rowsOK22 : semanticRows22.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data22 := by
  simp only [semanticRows22, Erdos23Certificate101To102H8Core.data22, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup22 (B : AdjMatrix 8) : rawGroup22 B = Erdos23Certificate101To102H8Core.g22 B := by
  change (EvaluatedRootGroup.prunedPair 0xd78 semanticRows22).evaluate B
    (degreePrunedRootSource B 6 0xd78) = _
  exact core_pairScore 0xd78 semanticRows22 B _ _ rowsOK22

theorem tagGroup22 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup22 B = Erdos23Certificate101To102H8Core.tg22 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xd78 (by decide +kernel)
  have auto := checkedAutos 6 0xd78 Erdos23Certificate101To102H8Core.autos22 Erdos23Certificate101To102H8Core.autOK22
  rw [coreGroup22 B]
  unfold Erdos23Certificate101To102H8Core.tg22 Erdos23Certificate101To102H8Core.g22
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd78 Erdos23Certificate101To102H8Core.autos22 auto separate _).symm

def rawGroup23 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group23.group.evaluate B (degreePrunedRootSource B 2 0x1)

theorem coreGroup23 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup23 B = Erdos23Certificate101To102H8Core.g23 B := by
  have auto := checkedAutos 2 0x1 Erdos23Certificate101To102H8Core.autos23 Erdos23Certificate101To102H8Core.autOK23
  unfold rawGroup23 Erdos23Certificate101To102H8Group23.group Erdos23Certificate101To102H8Core.g23 Erdos23Certificate101To102H8Core.coefficient23
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup23 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 2 Erdos23Certificate101To102H8Tags.models2) : rawGroup23 B = Erdos23Certificate101To102H8Core.tg23 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models2 Erdos23Certificate101To102H8Tags.modelSeparation2
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 2 0x1 Erdos23Certificate101To102H8Core.autos23 Erdos23Certificate101To102H8Core.autOK23
  rw [coreGroup23 B symm]
  unfold Erdos23Certificate101To102H8Core.tg23 Erdos23Certificate101To102H8Core.g23
  trans fastOrbitBlock 25 B (matrix 2 0x1) (listAveragedTwo (matrix 2 0x1) Erdos23Certificate101To102H8Core.coefficient23)
  · exact core_orbitGram 25 B (matrix 2 0x1) Erdos23Certificate101To102H8Core.autos23 auto Erdos23Certificate101To102H8Core.coefficient23
  · symm
    apply orbitGramRoots_tagged_eq (k := 2) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 2 0x1) Erdos23Certificate101To102H8Core.autos23 auto, listAveragedTwo_eq]

def rawGroup24 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group24.group.evaluate B (degreePrunedRootSource B 6 0xd70)

def semanticRows24 : List (ℕ × PairScoredRow 25 6 101 102 0xd70) := [
    (88219428953572224000, PairScoredRow.ofMoment 0xd70 [(0x1, -29321), (0x2, -29321), (0x3, -11195), (0x4, -29321), (0x5, -11195), (0x6, -11195), (0x7, -45220), (0x8, 29321), (0x10, 29321), (0x18, 11195), (0x20, 29321), (0x28, 11195), (0x30, 11195), (0x38, 45220)]),
    (137372353275193344000, PairScoredRow.ofMoment 0xd70 [(0x1, -32278), (0x2, -32278), (0x3, 21655), (0x4, -32278), (0x5, 21655), (0x6, 21655), (0x7, -21624), (0x8, 32278), (0x10, 32278), (0x18, -21655), (0x20, 32278), (0x28, -21655), (0x30, -21655), (0x38, 21624)]),
    (3420232214887724544000, PairScoredRow.ofMoment 0xd70 [(0x1, -24298), (0x2, -24298), (0x3, -16330), (0x4, -24298), (0x5, -16330), (0x6, -16330), (0x7, -49283), (0x8, 24298), (0x10, 24298), (0x18, 16330), (0x20, 24298), (0x28, 16330), (0x30, 16330), (0x38, 49283)])
  ]

theorem rowsOK24 : semanticRows24.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data24 := by
  simp only [semanticRows24, Erdos23Certificate101To102H8Core.data24, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup24 (B : AdjMatrix 8) : rawGroup24 B = Erdos23Certificate101To102H8Core.g24 B := by
  change (EvaluatedRootGroup.prunedPair 0xd70 semanticRows24).evaluate B
    (degreePrunedRootSource B 6 0xd70) = _
  exact core_pairScore 0xd70 semanticRows24 B _ _ rowsOK24

theorem tagGroup24 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup24 B = Erdos23Certificate101To102H8Core.tg24 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xd70 (by decide +kernel)
  have auto := checkedAutos 6 0xd70 Erdos23Certificate101To102H8Core.autos24 Erdos23Certificate101To102H8Core.autOK24
  rw [coreGroup24 B]
  unfold Erdos23Certificate101To102H8Core.tg24 Erdos23Certificate101To102H8Core.g24
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd70 Erdos23Certificate101To102H8Core.autos24 auto separate _).symm

def rawGroup25 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group25.group.evaluate B (degreePrunedRootSource B 4 0x3)

theorem coreGroup25 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup25 B = Erdos23Certificate101To102H8Core.g25 B := by
  have auto := checkedAutos 4 0x3 Erdos23Certificate101To102H8Core.autos25 Erdos23Certificate101To102H8Core.autOK25
  unfold rawGroup25 Erdos23Certificate101To102H8Group25.group Erdos23Certificate101To102H8Core.g25 Erdos23Certificate101To102H8Core.coefficient25
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup25 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate101To102H8Tags.models4) : rawGroup25 B = Erdos23Certificate101To102H8Core.tg25 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models4 Erdos23Certificate101To102H8Tags.modelSeparation4
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 4 0x3 Erdos23Certificate101To102H8Core.autos25 Erdos23Certificate101To102H8Core.autOK25
  rw [coreGroup25 B symm]
  unfold Erdos23Certificate101To102H8Core.tg25 Erdos23Certificate101To102H8Core.g25
  trans fastOrbitBlock 25 B (matrix 4 0x3) (listAveragedTwo (matrix 4 0x3) Erdos23Certificate101To102H8Core.coefficient25)
  · exact core_orbitGram 25 B (matrix 4 0x3) Erdos23Certificate101To102H8Core.autos25 auto Erdos23Certificate101To102H8Core.coefficient25
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x3 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x3) Erdos23Certificate101To102H8Core.autos25 auto, listAveragedTwo_eq]

def rawGroup26 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group26.group.evaluate B (degreePrunedRootSource B 6 0x3)

def semanticRows26 : List (ℕ × PairScoredRow 25 6 101 102 0x3) := [
    (2235842424954008640000000000000, PairScoredRow.ofCut 0x3 0x39 0x40405440545455 0x0),
    (2532316474643820480000000000000, PairScoredRow.ofCut 0x3 0x3e 0x2020202020203 0x0),
    (197796968477361792000, PairScoredRow.ofMoment 0x3 [(0x0, -4284), (0x1, -14829), (0x2, -16619), (0x4, -16619), (0x6, 17253), (0x8, 16266), (0x9, 14640), (0xa, -2813), (0xc, -2813), (0xe, -5610), (0x10, 16266), (0x11, 14640), (0x12, -2813), (0x14, -2813), (0x16, -5610), (0x18, -2683), (0x19, 1643), (0x1a, 16291), (0x1c, 16291), (0x1e, -33659), (0x20, 16266), (0x21, 14640), (0x22, -2813), (0x24, -2813), (0x26, -5610), (0x28, -2683), (0x29, 1643), (0x2a, 16291), (0x2c, 16291), (0x2e, -33659), (0x30, -2683), (0x31, 1643), (0x32, 16291), (0x34, 16291), (0x36, -33659), (0x38, 6248), (0x39, 3538), (0x3a, 33418), (0x3c, 33418), (0x3e, 5199)])
  ]

theorem rowsOK26 : semanticRows26.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data26 := by
  simp only [semanticRows26, Erdos23Certificate101To102H8Core.data26, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup26 (B : AdjMatrix 8) : rawGroup26 B = Erdos23Certificate101To102H8Core.g26 B := by
  change (EvaluatedRootGroup.prunedPair 0x3 semanticRows26).evaluate B
    (degreePrunedRootSource B 6 0x3) = _
  exact core_pairScore 0x3 semanticRows26 B _ _ rowsOK26

theorem tagGroup26 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup26 B = Erdos23Certificate101To102H8Core.tg26 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 6 0x3 Erdos23Certificate101To102H8Core.autos26 Erdos23Certificate101To102H8Core.autOK26
  rw [coreGroup26 B]
  unfold Erdos23Certificate101To102H8Core.tg26 Erdos23Certificate101To102H8Core.g26
  exact (core_taggedPairScore_eq B source.tags source.verified 0x3 Erdos23Certificate101To102H8Core.autos26 auto separate _).symm

def rawGroup27 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group27.group.evaluate B (degreePrunedRootSource B 6 0x44d)

def semanticRows27 : List (ℕ × PairScoredRow 25 6 101 102 0x44d) := [
    (6093927927581155200000000000000, PairScoredRow.ofCut 0x44d 0x5 0x1505050505050504 0x0)
  ]

theorem rowsOK27 : semanticRows27.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data27 := by
  simp only [semanticRows27, Erdos23Certificate101To102H8Core.data27, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup27 (B : AdjMatrix 8) : rawGroup27 B = Erdos23Certificate101To102H8Core.g27 B := by
  change (EvaluatedRootGroup.prunedPair 0x44d semanticRows27).evaluate B
    (degreePrunedRootSource B 6 0x44d) = _
  exact core_pairScore 0x44d semanticRows27 B _ _ rowsOK27

theorem tagGroup27 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup27 B = Erdos23Certificate101To102H8Core.tg27 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x44d (by decide +kernel)
  have auto := checkedAutos 6 0x44d Erdos23Certificate101To102H8Core.autos27 Erdos23Certificate101To102H8Core.autOK27
  rw [coreGroup27 B]
  unfold Erdos23Certificate101To102H8Core.tg27 Erdos23Certificate101To102H8Core.g27
  exact (core_taggedPairScore_eq B source.tags source.verified 0x44d Erdos23Certificate101To102H8Core.autos27 auto separate _).symm

def rawGroup28 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group28.group.evaluate B (degreePrunedRootSource B 6 0x5e)

def semanticRows28 : List (ℕ × PairScoredRow 25 6 101 102 0x5e) := [
    (1233674831989797120000000000000, PairScoredRow.ofCut 0x5e 0x2d 0x500041115000d 0x0),
    (22759768681750679040000000000000, PairScoredRow.ofCut 0x5e 0x3c 0xc0004000f 0x0),
    (7384871876255774208000, PairScoredRow.ofMoment 0x5e [(0x4, 37583), (0x8, -37583), (0x14, 27203), (0x18, -27203), (0x24, 28040), (0x28, -28040), (0x34, 45402), (0x38, -45402)]),
    (63310176652504320000, PairScoredRow.ofMoment 0x5e [(0x0, 7999), (0x1, 29309), (0x2, -147), (0x3, -31245), (0x4, -17604), (0x8, -17604), (0xc, 17359), (0x10, -31163), (0x12, -7037), (0x14, -309), (0x18, -309), (0x1c, -4789), (0x20, -1570), (0x21, -11965), (0x22, 378), (0x23, 36656), (0x24, 15062), (0x28, 15062), (0x2c, 1304), (0x30, 22706), (0x32, -17218), (0x34, 31282), (0x38, 31282), (0x3c, -37707)]),
    (3352279593286584576000, PairScoredRow.ofMoment 0x5e [(0x0, -22359), (0x1, -4631), (0x2, 25302), (0x3, 30756), (0x4, 8118), (0x8, 8118), (0xc, -2525), (0x10, -34643), (0x12, -7532), (0x14, -21662), (0x18, -21662), (0x1c, -1140), (0x20, -11991), (0x21, -8590), (0x22, 5838), (0x23, 28126), (0x24, -1518), (0x28, -1518), (0x2c, 25662), (0x30, -17681), (0x32, 2593), (0x34, -42023), (0x38, -42023), (0x3c, 809)]),
    (5412922125186191616000, PairScoredRow.ofMoment 0x5e [(0x0, -24011), (0x1, 7764), (0x2, -28243), (0x3, 22719), (0x4, 7045), (0x8, 7045), (0xc, 1425), (0x10, 7935), (0x12, -17399), (0x14, -5198), (0x18, -5198), (0x1c, -9235), (0x20, -76), (0x21, 41992), (0x22, -23800), (0x23, 11863), (0x24, -15444), (0x28, -15444), (0x2c, -7018), (0x30, -31022), (0x32, -22756), (0x34, -27575), (0x38, -27575), (0x3c, 38017)]),
    (3362075827648344576000, PairScoredRow.ofMoment 0x5e [(0x0, -17919), (0x1, -771), (0x2, 7209), (0x3, -17126), (0x4, -32405), (0x8, -32405), (0xc, 6325), (0x10, -28398), (0x12, 16035), (0x14, 2249), (0x18, 2249), (0x1c, 1235), (0x20, -23237), (0x21, -17482), (0x22, 14455), (0x23, 45914), (0x24, 3078), (0x28, 3078), (0x2c, 26), (0x30, -1261), (0x32, 12070), (0x34, 34246), (0x38, 34246), (0x3c, -21051)])
  ]

theorem rowsOK28 : semanticRows28.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data28 := by
  simp only [semanticRows28, Erdos23Certificate101To102H8Core.data28, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup28 (B : AdjMatrix 8) : rawGroup28 B = Erdos23Certificate101To102H8Core.g28 B := by
  change (EvaluatedRootGroup.prunedPair 0x5e semanticRows28).evaluate B
    (degreePrunedRootSource B 6 0x5e) = _
  exact core_pairScore 0x5e semanticRows28 B _ _ rowsOK28

theorem tagGroup28 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup28 B = Erdos23Certificate101To102H8Core.tg28 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x5e (by decide +kernel)
  have auto := checkedAutos 6 0x5e Erdos23Certificate101To102H8Core.autos28 Erdos23Certificate101To102H8Core.autOK28
  rw [coreGroup28 B]
  unfold Erdos23Certificate101To102H8Core.tg28 Erdos23Certificate101To102H8Core.g28
  exact (core_taggedPairScore_eq B source.tags source.verified 0x5e Erdos23Certificate101To102H8Core.autos28 auto separate _).symm

def rawGroup29 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group29.group.evaluate B (degreePrunedRootSource B 6 0xde)

def semanticRows29 : List (ℕ × PairScoredRow 25 6 101 102 0xde) := [
    (7748170167682042560000000000000, PairScoredRow.ofCut 0xde 0x23 0x1000000011111111 0x0),
    (1135349065691628480000000000000, PairScoredRow.ofCut 0xde 0x3 0x1111111f11101000 0x0),
    (329384584389522816000, PairScoredRow.ofMoment 0xde [(0x0, -29614), (0x1, -8445), (0x2, -8445), (0x3, -24962), (0x4, 5717), (0x8, 5717), (0xc, 13284), (0x10, 5717), (0x14, 13284), (0x18, 13284), (0x1c, 45213), (0x20, -19568), (0x21, -36150), (0x22, -36150), (0x23, -9459), (0x24, 9718), (0x28, 9718), (0x2c, 9640), (0x30, 9718), (0x34, 9640), (0x38, 9640), (0x3c, 45138)])
  ]

theorem rowsOK29 : semanticRows29.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data29 := by
  simp only [semanticRows29, Erdos23Certificate101To102H8Core.data29, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup29 (B : AdjMatrix 8) : rawGroup29 B = Erdos23Certificate101To102H8Core.g29 B := by
  change (EvaluatedRootGroup.prunedPair 0xde semanticRows29).evaluate B
    (degreePrunedRootSource B 6 0xde) = _
  exact core_pairScore 0xde semanticRows29 B _ _ rowsOK29

theorem tagGroup29 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup29 B = Erdos23Certificate101To102H8Core.tg29 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xde (by decide +kernel)
  have auto := checkedAutos 6 0xde Erdos23Certificate101To102H8Core.autos29 Erdos23Certificate101To102H8Core.autOK29
  rw [coreGroup29 B]
  unfold Erdos23Certificate101To102H8Core.tg29 Erdos23Certificate101To102H8Core.g29
  exact (core_taggedPairScore_eq B source.tags source.verified 0xde Erdos23Certificate101To102H8Core.autos29 auto separate _).symm

def rawGroup30 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group30.group.evaluate B (degreePrunedRootSource B 6 0xce6)

def semanticRows30 : List (ℕ × PairScoredRow 25 6 101 102 0xce6) := [
    (26518432757366753280000000000000, PairScoredRow.ofCut 0xce6 0x34 0x10001000f0f 0x0)
  ]

theorem rowsOK30 : semanticRows30.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data30 := by
  simp only [semanticRows30, Erdos23Certificate101To102H8Core.data30, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup30 (B : AdjMatrix 8) : rawGroup30 B = Erdos23Certificate101To102H8Core.g30 B := by
  change (EvaluatedRootGroup.prunedPair 0xce6 semanticRows30).evaluate B
    (degreePrunedRootSource B 6 0xce6) = _
  exact core_pairScore 0xce6 semanticRows30 B _ _ rowsOK30

theorem tagGroup30 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup30 B = Erdos23Certificate101To102H8Core.tg30 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xce6 (by decide +kernel)
  have auto := checkedAutos 6 0xce6 Erdos23Certificate101To102H8Core.autos30 Erdos23Certificate101To102H8Core.autOK30
  rw [coreGroup30 B]
  unfold Erdos23Certificate101To102H8Core.tg30 Erdos23Certificate101To102H8Core.g30
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce6 Erdos23Certificate101To102H8Core.autos30 auto separate _).symm

def rawGroup31 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group31.group.evaluate B (degreePrunedRootSource B 6 0x44c)

def semanticRows31 : List (ℕ × PairScoredRow 25 6 101 102 0x44c) := [
    (1520698808030814720000000000000, PairScoredRow.ofCut 0x44c 0x3a 0x1010101010103a 0x0),
    (3090445407683859456000, PairScoredRow.ofMoment 0x44c [(0x0, -13652), (0x1, 6078), (0x2, -1917), (0x3, 4554), (0x4, -1917), (0x5, 4554), (0x8, 40579), (0xa, 2470), (0xc, 2470), (0x10, 40579), (0x12, 2470), (0x14, 2470), (0x18, 1773), (0x1a, -26398), (0x1c, -26398), (0x20, 40579), (0x22, 2470), (0x24, 2470), (0x28, 1773), (0x2a, -26398), (0x2c, -26398), (0x30, 1773), (0x32, -26398), (0x34, -26398), (0x38, 22956), (0x3a, -4098), (0x3c, -4098)]),
    (1127963680541470080000, PairScoredRow.ofMoment 0x44c [(0x0, -50508), (0x1, 5970), (0x2, -26326), (0x3, 16152), (0x4, -26326), (0x5, 16152), (0x8, -5953), (0xa, -20292), (0xc, -20292), (0x10, -5953), (0x12, -20292), (0x14, -20292), (0x18, 21455), (0x1a, 10408), (0x1c, 10408), (0x20, -5953), (0x22, -20292), (0x24, -20292), (0x28, 21455), (0x2a, 10408), (0x2c, 10408), (0x30, 21455), (0x32, 10408), (0x34, 10408), (0x38, -25153), (0x3a, 11511), (0x3c, 11511)]),
    (3011472382840447680000000000000, PairScoredRow.ofCut 0x44c 0x1 0x1515151515151500 0x0),
    (474751943969643648000, PairScoredRow.ofMoment 0x44c [(0x0, 23822), (0x1, -12388), (0x2, 27161), (0x3, 20346), (0x4, 27161), (0x5, 20346), (0x8, -10372), (0xa, -1020), (0xc, -1020), (0x10, -10372), (0x12, -1020), (0x14, -1020), (0x18, -22766), (0x1a, -12809), (0x1c, -12809), (0x20, -10372), (0x22, -1020), (0x24, -1020), (0x28, -22766), (0x2a, -12809), (0x2c, -12809), (0x30, -22766), (0x32, -12809), (0x34, -12809), (0x38, -59390), (0x3a, -17032), (0x3c, -17032)]),
    (3900327136183558080000000000000, PairScoredRow.ofCut 0x44c 0x3a 0x1100111133 0x0),
    (1127677527522475776000, PairScoredRow.ofMoment 0x44c [(0x0, 19128), (0x1, 16680), (0x2, -5899), (0x3, -20451), (0x4, -5899), (0x5, -20451), (0x8, 33165), (0xa, 13045), (0xc, 13045), (0x10, 33165), (0x12, 13045), (0x14, 13045), (0x18, 7327), (0x1a, -19506), (0x1c, -19506), (0x20, 33165), (0x22, 13045), (0x24, 13045), (0x28, 7327), (0x2a, -19506), (0x2c, -19506), (0x30, 7327), (0x32, -19506), (0x34, -19506), (0x38, -35165), (0x3a, 14975), (0x3c, 14975)]),
    (470534333115990528000, PairScoredRow.ofMoment 0x44c [(0x0, 9681), (0x1, 13027), (0x2, 7391), (0x3, -4337), (0x4, 7391), (0x5, -4337), (0x8, 29259), (0xa, 6976), (0xc, 6976), (0x10, 29259), (0x12, 6976), (0x14, 6976), (0x18, -28249), (0x1a, -20985), (0x1c, -20985), (0x20, 29259), (0x22, 6976), (0x24, 6976), (0x28, -28249), (0x2a, -20985), (0x2c, -20985), (0x30, -28249), (0x32, -20985), (0x34, -20985), (0x38, 40638), (0x3a, -4579), (0x3c, -4579)]),
    (186048294474430080000, PairScoredRow.ofMoment 0x44c [(0x0, 10941), (0x1, -42429), (0x2, 33804), (0x3, -5265), (0x4, 33804), (0x5, -5265), (0x8, -16144), (0xa, 5403), (0xc, 5403), (0x10, -16144), (0x12, 5403), (0x14, 5403), (0x18, -28783), (0x1a, 15217), (0x1c, 15217), (0x20, -16144), (0x22, 5403), (0x24, 5403), (0x28, -28783), (0x2a, 15217), (0x2c, 15217), (0x30, -28783), (0x32, 15217), (0x34, 15217), (0x38, 25114), (0x3a, -11765), (0x3c, -11765)])
  ]

theorem rowsOK31 : semanticRows31.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data31 := by
  simp only [semanticRows31, Erdos23Certificate101To102H8Core.data31, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup31 (B : AdjMatrix 8) : rawGroup31 B = Erdos23Certificate101To102H8Core.g31 B := by
  change (EvaluatedRootGroup.prunedPair 0x44c semanticRows31).evaluate B
    (degreePrunedRootSource B 6 0x44c) = _
  exact core_pairScore 0x44c semanticRows31 B _ _ rowsOK31

theorem tagGroup31 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup31 B = Erdos23Certificate101To102H8Core.tg31 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x44c (by decide +kernel)
  have auto := checkedAutos 6 0x44c Erdos23Certificate101To102H8Core.autos31 Erdos23Certificate101To102H8Core.autOK31
  rw [coreGroup31 B]
  unfold Erdos23Certificate101To102H8Core.tg31 Erdos23Certificate101To102H8Core.g31
  exact (core_taggedPairScore_eq B source.tags source.verified 0x44c Erdos23Certificate101To102H8Core.autos31 auto separate _).symm

def rawGroup32 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group32.group.evaluate B (degreePrunedRootSource B 1 0x0)

def rawGroup33 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group33.group.evaluate B (degreePrunedRootSource B 4 0x1)

theorem coreGroup33 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup33 B = Erdos23Certificate101To102H8Core.g33 B := by
  have auto := checkedAutos 4 0x1 Erdos23Certificate101To102H8Core.autos33 Erdos23Certificate101To102H8Core.autOK33
  unfold rawGroup33 Erdos23Certificate101To102H8Group33.group Erdos23Certificate101To102H8Core.g33 Erdos23Certificate101To102H8Core.coefficient33
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup33 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate101To102H8Tags.models4) : rawGroup33 B = Erdos23Certificate101To102H8Core.tg33 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models4 Erdos23Certificate101To102H8Tags.modelSeparation4
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 4 0x1 Erdos23Certificate101To102H8Core.autos33 Erdos23Certificate101To102H8Core.autOK33
  rw [coreGroup33 B symm]
  unfold Erdos23Certificate101To102H8Core.tg33 Erdos23Certificate101To102H8Core.g33
  trans fastOrbitBlock 25 B (matrix 4 0x1) (listAveragedTwo (matrix 4 0x1) Erdos23Certificate101To102H8Core.coefficient33)
  · exact core_orbitGram 25 B (matrix 4 0x1) Erdos23Certificate101To102H8Core.autos33 auto Erdos23Certificate101To102H8Core.coefficient33
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1) Erdos23Certificate101To102H8Core.autos33 auto, listAveragedTwo_eq]

def rawGroup34 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group34.group.evaluate B (degreePrunedRootSource B 3 0x1)

theorem coreGroup34 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup34 B = Erdos23Certificate101To102H8Core.g34 B := by
  have auto := checkedAutos 3 0x1 Erdos23Certificate101To102H8Core.autos34 Erdos23Certificate101To102H8Core.autOK34
  unfold rawGroup34 Erdos23Certificate101To102H8Group34.group Erdos23Certificate101To102H8Core.g34 Erdos23Certificate101To102H8Core.coefficient34
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup34 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate101To102H8Tags.models3) : rawGroup34 B = Erdos23Certificate101To102H8Core.tg34 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models3 Erdos23Certificate101To102H8Tags.modelSeparation3
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 3 0x1 Erdos23Certificate101To102H8Core.autos34 Erdos23Certificate101To102H8Core.autOK34
  rw [coreGroup34 B symm]
  unfold Erdos23Certificate101To102H8Core.tg34 Erdos23Certificate101To102H8Core.g34
  trans fastOrbitBlock 25 B (matrix 3 0x1) (listAveragedTwo (matrix 3 0x1) Erdos23Certificate101To102H8Core.coefficient34)
  · exact core_orbitGram 25 B (matrix 3 0x1) Erdos23Certificate101To102H8Core.autos34 auto Erdos23Certificate101To102H8Core.coefficient34
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x1) Erdos23Certificate101To102H8Core.autos34 auto, listAveragedTwo_eq]

def rawGroup35 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group35.group.evaluate B (degreePrunedRootSource B 3 0x3)

theorem coreGroup35 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup35 B = Erdos23Certificate101To102H8Core.g35 B := by
  have auto := checkedAutos 3 0x3 Erdos23Certificate101To102H8Core.autos35 Erdos23Certificate101To102H8Core.autOK35
  unfold rawGroup35 Erdos23Certificate101To102H8Group35.group Erdos23Certificate101To102H8Core.g35 Erdos23Certificate101To102H8Core.coefficient35
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup35 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate101To102H8Tags.models3) : rawGroup35 B = Erdos23Certificate101To102H8Core.tg35 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models3 Erdos23Certificate101To102H8Tags.modelSeparation3
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 3 0x3 Erdos23Certificate101To102H8Core.autos35 Erdos23Certificate101To102H8Core.autOK35
  rw [coreGroup35 B symm]
  unfold Erdos23Certificate101To102H8Core.tg35 Erdos23Certificate101To102H8Core.g35
  trans fastOrbitBlock 25 B (matrix 3 0x3) (listAveragedTwo (matrix 3 0x3) Erdos23Certificate101To102H8Core.coefficient35)
  · exact core_orbitGram 25 B (matrix 3 0x3) Erdos23Certificate101To102H8Core.autos35 auto Erdos23Certificate101To102H8Core.coefficient35
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x3 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x3) Erdos23Certificate101To102H8Core.autos35 auto, listAveragedTwo_eq]

def rawGroup36 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group36.group.evaluate B (degreePrunedRootSource B 4 0xd)

theorem coreGroup36 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup36 B = Erdos23Certificate101To102H8Core.g36 B := by
  have auto := checkedAutos 4 0xd Erdos23Certificate101To102H8Core.autos36 Erdos23Certificate101To102H8Core.autOK36
  unfold rawGroup36 Erdos23Certificate101To102H8Group36.group Erdos23Certificate101To102H8Core.g36 Erdos23Certificate101To102H8Core.coefficient36
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup36 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate101To102H8Tags.models4) : rawGroup36 B = Erdos23Certificate101To102H8Core.tg36 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models4 Erdos23Certificate101To102H8Tags.modelSeparation4
    source.tags source.recognized 0xd (by decide +kernel)
  have auto := checkedAutos 4 0xd Erdos23Certificate101To102H8Core.autos36 Erdos23Certificate101To102H8Core.autOK36
  rw [coreGroup36 B symm]
  unfold Erdos23Certificate101To102H8Core.tg36 Erdos23Certificate101To102H8Core.g36
  trans fastOrbitBlock 25 B (matrix 4 0xd) (listAveragedTwo (matrix 4 0xd) Erdos23Certificate101To102H8Core.coefficient36)
  · exact core_orbitGram 25 B (matrix 4 0xd) Erdos23Certificate101To102H8Core.autos36 auto Erdos23Certificate101To102H8Core.coefficient36
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xd symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xd) Erdos23Certificate101To102H8Core.autos36 auto, listAveragedTwo_eq]

def rawGroup37 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group37.group.evaluate B (degreePrunedRootSource B 6 0xce2)

def semanticRows37 : List (ℕ × PairScoredRow 25 6 101 102 0xce2) := [
    (1356742851214544640000, PairScoredRow.ofMoment 0xce2 [(0x10, -41795), (0x14, -35442), (0x18, -44688), (0x20, 41795), (0x24, 35442), (0x28, 44688)]),
    (155506253483395584000, PairScoredRow.ofMoment 0xce2 [(0x0, 20953), (0x1, -19416), (0x2, 23545), (0x3, -6244), (0x4, 6598), (0x6, 18419), (0x8, 13937), (0x9, -15388), (0xa, 41557), (0xb, 6265), (0x10, -4208), (0x14, -36547), (0x18, 33126), (0x20, -4208), (0x24, -36547), (0x28, 33126), (0x30, -21307), (0x34, 2990), (0x38, -25419)]),
    (899807848461156096000, PairScoredRow.ofMoment 0xce2 [(0x0, 34172), (0x1, -3966), (0x2, 1797), (0x3, -7236), (0x4, 22663), (0x6, 4685), (0x8, 21773), (0x9, -38811), (0xa, -9278), (0xb, -53725), (0x10, 33851), (0x14, 12176), (0x18, -11441), (0x20, 33851), (0x24, 12176), (0x28, -11441), (0x30, 5822), (0x34, 19108), (0x38, -4846)]),
    (19259933312454912000, PairScoredRow.ofMoment 0xce2 [(0x0, 35887), (0x1, 3527), (0x2, -16474), (0x3, 9673), (0x4, 24339), (0x6, -22064), (0x8, -703), (0x9, 3828), (0xa, 4086), (0xb, -57247), (0x10, 23049), (0x14, 25454), (0x18, -11787), (0x20, 23049), (0x24, 25454), (0x28, -11787), (0x30, 11819), (0x34, -24575), (0x38, 23804)])
  ]

theorem rowsOK37 : semanticRows37.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data37 := by
  simp only [semanticRows37, Erdos23Certificate101To102H8Core.data37, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup37 (B : AdjMatrix 8) : rawGroup37 B = Erdos23Certificate101To102H8Core.g37 B := by
  change (EvaluatedRootGroup.prunedPair 0xce2 semanticRows37).evaluate B
    (degreePrunedRootSource B 6 0xce2) = _
  exact core_pairScore 0xce2 semanticRows37 B _ _ rowsOK37

theorem tagGroup37 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup37 B = Erdos23Certificate101To102H8Core.tg37 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xce2 (by decide +kernel)
  have auto := checkedAutos 6 0xce2 Erdos23Certificate101To102H8Core.autos37 Erdos23Certificate101To102H8Core.autOK37
  rw [coreGroup37 B]
  unfold Erdos23Certificate101To102H8Core.tg37 Erdos23Certificate101To102H8Core.g37
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce2 Erdos23Certificate101To102H8Core.autos37 auto separate _).symm

def rawGroup38 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group38.group.evaluate B (degreePrunedRootSource B 6 0x456)

def semanticRows38 : List (ℕ × PairScoredRow 25 6 101 102 0x456) := [
    (10861690110851010816000, PairScoredRow.ofMoment 0x456 [(0x10, -37708), (0x12, -32439), (0x14, -20960), (0x18, -17259), (0x1c, -42292), (0x20, 37708), (0x22, 32439), (0x24, 20960), (0x28, 17259), (0x2c, 42292)]),
    (6252690910046853888000, PairScoredRow.ofMoment 0x456 [(0x0, -8740), (0x1, 35830), (0x2, -7568), (0x3, -4560), (0x4, 4995), (0x8, -11879), (0x9, 4411), (0xc, -2128), (0x10, -7269), (0x12, -37783), (0x14, 31479), (0x18, -13034), (0x1c, 31714), (0x20, -7269), (0x22, -37783), (0x24, 31479), (0x28, -13034), (0x2c, 31714), (0x30, -14912), (0x32, 10636), (0x34, 9378), (0x38, -13450), (0x3c, -21756)])
  ]

theorem rowsOK38 : semanticRows38.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data38 := by
  simp only [semanticRows38, Erdos23Certificate101To102H8Core.data38, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup38 (B : AdjMatrix 8) : rawGroup38 B = Erdos23Certificate101To102H8Core.g38 B := by
  change (EvaluatedRootGroup.prunedPair 0x456 semanticRows38).evaluate B
    (degreePrunedRootSource B 6 0x456) = _
  exact core_pairScore 0x456 semanticRows38 B _ _ rowsOK38

theorem tagGroup38 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup38 B = Erdos23Certificate101To102H8Core.tg38 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x456 (by decide +kernel)
  have auto := checkedAutos 6 0x456 Erdos23Certificate101To102H8Core.autos38 Erdos23Certificate101To102H8Core.autOK38
  rw [coreGroup38 B]
  unfold Erdos23Certificate101To102H8Core.tg38 Erdos23Certificate101To102H8Core.g38
  exact (core_taggedPairScore_eq B source.tags source.verified 0x456 Erdos23Certificate101To102H8Core.autos38 auto separate _).symm

def rawGroup39 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group39.group.evaluate B (degreePrunedRootSource B 6 0xb)

def semanticRows39 : List (ℕ × PairScoredRow 25 6 101 102 0xb) := [
    (4310329244563077120000000000000, PairScoredRow.ofCut 0xb 0x3e 0x200020117 0x0),
    (414039072877702272000, PairScoredRow.ofMoment 0xb [(0x0, -12825), (0x1, -1412), (0x2, -4426), (0x4, -4426), (0x6, 14638), (0x8, -4426), (0xa, 14638), (0xc, 14638), (0xe, -5253), (0x10, -25330), (0x11, -6263), (0x12, -21359), (0x14, -21359), (0x16, 25427), (0x18, -21359), (0x1a, 25427), (0x1c, 25427), (0x1e, 21493), (0x20, -25330), (0x21, -6263), (0x22, -21359), (0x24, -21359), (0x26, 25427), (0x28, -21359), (0x2a, 25427), (0x2c, 25427), (0x2e, 21493), (0x30, 532), (0x31, 5056), (0x32, -6012), (0x34, -6012), (0x36, 102), (0x38, -6012), (0x3a, 102), (0x3c, 102), (0x3e, 8242)])
  ]

theorem rowsOK39 : semanticRows39.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data39 := by
  simp only [semanticRows39, Erdos23Certificate101To102H8Core.data39, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup39 (B : AdjMatrix 8) : rawGroup39 B = Erdos23Certificate101To102H8Core.g39 B := by
  change (EvaluatedRootGroup.prunedPair 0xb semanticRows39).evaluate B
    (degreePrunedRootSource B 6 0xb) = _
  exact core_pairScore 0xb semanticRows39 B _ _ rowsOK39

theorem tagGroup39 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup39 B = Erdos23Certificate101To102H8Core.tg39 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0xb (by decide +kernel)
  have auto := checkedAutos 6 0xb Erdos23Certificate101To102H8Core.autos39 Erdos23Certificate101To102H8Core.autOK39
  rw [coreGroup39 B]
  unfold Erdos23Certificate101To102H8Core.tg39 Erdos23Certificate101To102H8Core.g39
  exact (core_taggedPairScore_eq B source.tags source.verified 0xb Erdos23Certificate101To102H8Core.autos39 auto separate _).symm

def rawGroup40 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group40.group.evaluate B (degreePrunedRootSource B 4 0x0)

theorem coreGroup40 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup40 B = Erdos23Certificate101To102H8Core.g40 B := by
  have auto := checkedAutos 4 0x0 Erdos23Certificate101To102H8Core.autos40 Erdos23Certificate101To102H8Core.autOK40
  unfold rawGroup40 Erdos23Certificate101To102H8Group40.group Erdos23Certificate101To102H8Core.g40 Erdos23Certificate101To102H8Core.coefficient40
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup40 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate101To102H8Tags.models4) : rawGroup40 B = Erdos23Certificate101To102H8Core.tg40 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models4 Erdos23Certificate101To102H8Tags.modelSeparation4
    source.tags source.recognized 0x0 (by decide +kernel)
  have auto := checkedAutos 4 0x0 Erdos23Certificate101To102H8Core.autos40 Erdos23Certificate101To102H8Core.autOK40
  rw [coreGroup40 B symm]
  unfold Erdos23Certificate101To102H8Core.tg40 Erdos23Certificate101To102H8Core.g40
  trans fastOrbitBlock 25 B (matrix 4 0x0) (listAveragedTwo (matrix 4 0x0) Erdos23Certificate101To102H8Core.coefficient40)
  · exact core_orbitGram 25 B (matrix 4 0x0) Erdos23Certificate101To102H8Core.autos40 auto Erdos23Certificate101To102H8Core.coefficient40
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x0 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x0) Erdos23Certificate101To102H8Core.autos40 auto, listAveragedTwo_eq]

def rawGroup41 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group41.group.evaluate B (degreePrunedRootSource B 4 0x1e)

theorem coreGroup41 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup41 B = Erdos23Certificate101To102H8Core.g41 B := by
  have auto := checkedAutos 4 0x1e Erdos23Certificate101To102H8Core.autos41 Erdos23Certificate101To102H8Core.autOK41
  unfold rawGroup41 Erdos23Certificate101To102H8Group41.group Erdos23Certificate101To102H8Core.g41 Erdos23Certificate101To102H8Core.coefficient41
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup41 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate101To102H8Tags.models4) : rawGroup41 B = Erdos23Certificate101To102H8Core.tg41 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models4 Erdos23Certificate101To102H8Tags.modelSeparation4
    source.tags source.recognized 0x1e (by decide +kernel)
  have auto := checkedAutos 4 0x1e Erdos23Certificate101To102H8Core.autos41 Erdos23Certificate101To102H8Core.autOK41
  rw [coreGroup41 B symm]
  unfold Erdos23Certificate101To102H8Core.tg41 Erdos23Certificate101To102H8Core.g41
  trans fastOrbitBlock 25 B (matrix 4 0x1e) (listAveragedTwo (matrix 4 0x1e) Erdos23Certificate101To102H8Core.coefficient41)
  · exact core_orbitGram 25 B (matrix 4 0x1e) Erdos23Certificate101To102H8Core.autos41 auto Erdos23Certificate101To102H8Core.coefficient41
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x1e symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1e) Erdos23Certificate101To102H8Core.autos41 auto, listAveragedTwo_eq]

def rawGroup42 (B : AdjMatrix 8) : ℤ := Erdos23Certificate101To102H8Group42.group.evaluate B (degreePrunedRootSource B 6 0x49e)

def semanticRows42 : List (ℕ × PairScoredRow 25 6 101 102 0x49e) := [
    (3888536876285048064000, PairScoredRow.ofMoment 0x49e [(0x0, 20857), (0x1, 23756), (0x2, 23756), (0x3, 31778), (0x4, 1948), (0x8, 1948), (0xc, -8598), (0x10, 15647), (0x11, 8813), (0x14, -13251), (0x18, -13251), (0x1c, -38213), (0x20, 15647), (0x22, 8813), (0x24, -13251), (0x28, -13251), (0x2c, -38213), (0x30, -17524), (0x34, -22589), (0x38, -22589), (0x3c, -41827)])
  ]

theorem rowsOK42 : semanticRows42.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate101To102H8Core.data42 := by
  simp only [semanticRows42, Erdos23Certificate101To102H8Core.data42, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup42 (B : AdjMatrix 8) : rawGroup42 B = Erdos23Certificate101To102H8Core.g42 B := by
  change (EvaluatedRootGroup.prunedPair 0x49e semanticRows42).evaluate B
    (degreePrunedRootSource B 6 0x49e) = _
  exact core_pairScore 0x49e semanticRows42 B _ _ rowsOK42

theorem tagGroup42 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate101To102H8Tags.models6) : rawGroup42 B = Erdos23Certificate101To102H8Core.tg42 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate101To102H8Tags.models6 Erdos23Certificate101To102H8Tags.modelSeparation6
    source.tags source.recognized 0x49e (by decide +kernel)
  have auto := checkedAutos 6 0x49e Erdos23Certificate101To102H8Core.autos42 Erdos23Certificate101To102H8Core.autOK42
  rw [coreGroup42 B]
  unfold Erdos23Certificate101To102H8Core.tg42 Erdos23Certificate101To102H8Core.g42
  exact (core_taggedPairScore_eq B source.tags source.verified 0x49e Erdos23Certificate101To102H8Core.autos42 auto separate _).symm

theorem score_eq_groups (B : AdjMatrix 8) :
    score B = rawGroup0 B + (rawGroup1 B + (rawGroup2 B + (rawGroup3 B + (rawGroup4 B + (rawGroup5 B + (rawGroup6 B + (rawGroup7 B + (rawGroup8 B + (rawGroup9 B + (rawGroup10 B + (rawGroup11 B + (rawGroup12 B + (rawGroup13 B + (rawGroup14 B + (rawGroup15 B + (rawGroup16 B + (rawGroup17 B + (rawGroup18 B + (rawGroup19 B + (rawGroup20 B + (rawGroup21 B + (rawGroup22 B + (rawGroup23 B + (rawGroup24 B + (rawGroup25 B + (rawGroup26 B + (rawGroup27 B + (rawGroup28 B + (rawGroup29 B + (rawGroup30 B + (rawGroup31 B + (rawGroup32 B + (rawGroup33 B + (rawGroup34 B + (rawGroup35 B + (rawGroup36 B + (rawGroup37 B + (rawGroup38 B + (rawGroup39 B + (rawGroup40 B + (rawGroup41 B + (rawGroup42 B + 0)))))))))))))))))))))))))))))))))))))))))) := rfl

end Erdos23Certificate101To102H8
