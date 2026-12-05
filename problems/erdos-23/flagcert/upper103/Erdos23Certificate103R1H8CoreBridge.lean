import Erdos23Certificate103R1H8Chunks
import FlagReplayCorePlain
import Erdos23Certificate103R1H8CoreData

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
open scoped BigOperators
set_option maxHeartbeats 350000
set_option maxRecDepth 12000

theorem coreGroup0 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group0.group.evaluate B (degreePrunedRootSource B 4 0x1) = Erdos23Certificate103R1H8Core.g0 B := by
  unfold Erdos23Certificate103R1H8Group0.group Erdos23Certificate103R1H8Core.g0
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData0, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup1 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group1.group.evaluate B (degreePrunedRootSource B 4 0x3) = Erdos23Certificate103R1H8Core.g1 B := by
  unfold Erdos23Certificate103R1H8Group1.group Erdos23Certificate103R1H8Core.g1
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData1, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup2 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group2.group.evaluate B (degreePrunedRootSource B 4 0xb) = Erdos23Certificate103R1H8Core.g2 B := by
  unfold Erdos23Certificate103R1H8Group2.group Erdos23Certificate103R1H8Core.g2
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup3 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group3.group.evaluate B (degreePrunedRootSource B 5 0x0) = Erdos23Certificate103R1H8Core.g3 B := by
  unfold Erdos23Certificate103R1H8Group3.group Erdos23Certificate103R1H8Core.g3
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData3, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup4 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group4.group.evaluate B (degreePrunedRootSource B 5 0x4b) = Erdos23Certificate103R1H8Core.g4 B := by
  unfold Erdos23Certificate103R1H8Group4.group Erdos23Certificate103R1H8Core.g4
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup5 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group5.group.evaluate B (degreePrunedRootSource B 5 0xc) = Erdos23Certificate103R1H8Core.g5 B := by
  unfold Erdos23Certificate103R1H8Group5.group Erdos23Certificate103R1H8Core.g5
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData5, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup6 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group6.group.evaluate B (degreePrunedRootSource B 5 0x4c) = Erdos23Certificate103R1H8Core.g6 B := by
  unfold Erdos23Certificate103R1H8Group6.group Erdos23Certificate103R1H8Core.g6
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData6, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup7 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group7.group.evaluate B (degreePrunedRootSource B 5 0xde) = Erdos23Certificate103R1H8Core.g7 B := by
  unfold Erdos23Certificate103R1H8Group7.group Erdos23Certificate103R1H8Core.g7
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData7, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

private def semanticRows8 : List (ℕ × PairScoredRow 25 6 103 103 0x0) := [
    (284973400000000000, PairScoredRow.ofUpper 0x0),
    (9657796900000000000, PairScoredRow.ofCut 0x0 0x0 0xfffefee8fffefee8 0x0)
  ]

private theorem pairDataCorrect8 : semanticRows8.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData8 := by rfl

theorem coreGroup8 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group8.group.evaluate B (degreePrunedRootSource B 6 0x0) = Erdos23Certificate103R1H8Core.g8 B := by
  change (EvaluatedRootGroup.prunedPair 0x0 semanticRows8).evaluate B _ = _
  exact core_pairScore 0x0 semanticRows8 B _ _ pairDataCorrect8

theorem corePinnedGroup8 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g8 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x0) Erdos23Certificate103R1H8Core.pairData8 v := by
  rw [← coreGroup8 B]
  change (EvaluatedRootGroup.prunedPair 0x0 semanticRows8).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x0 semanticRows8 B _ pivot pairDataCorrect8

private def semanticRows9 : List (ℕ × PairScoredRow 25 6 103 103 0x3) := [
    (76351500000000000000, PairScoredRow.ofLower 0x3),
    (108319494000000000000, PairScoredRow.ofCut 0x3 0x3e 0x300030317 0x0),
    (168571116000000000000, PairScoredRow.ofCut 0x3 0x39 0x40405440545455 0x0),
    (44775552000000000000, PairScoredRow.ofCut 0x3 0x3e 0x2020202020203 0x0),
    (50803708800, PairScoredRow.ofMoment 0x3 [(0x0, -4284), (0x1, -14829), (0x2, -16619), (0x4, -16619), (0x6, 17253), (0x8, 16266), (0x9, 14640), (0xa, -2813), (0xc, -2813), (0xe, -5610), (0x10, 16266), (0x11, 14640), (0x12, -2813), (0x14, -2813), (0x16, -5610), (0x18, -2683), (0x19, 1643), (0x1a, 16291), (0x1c, 16291), (0x1e, -33659), (0x20, 16266), (0x21, 14640), (0x22, -2813), (0x24, -2813), (0x26, -5610), (0x28, -2683), (0x29, 1643), (0x2a, 16291), (0x2c, 16291), (0x2e, -33659), (0x30, -2683), (0x31, 1643), (0x32, 16291), (0x34, 16291), (0x36, -33659), (0x38, 6248), (0x39, 3538), (0x3a, 33418), (0x3c, 33418), (0x3e, 5199)]),
    (24219556800, PairScoredRow.ofMoment 0x3 [(0x0, -10047), (0x1, 54362), (0x2, -8310), (0x4, -8310), (0x6, -35194), (0x8, 9419), (0x9, -11102), (0xa, 8668), (0xc, 8668), (0xe, -8172), (0x10, 9419), (0x11, -11102), (0x12, 8668), (0x14, 8668), (0x16, -8172), (0x18, -10502), (0x19, -1399), (0x1a, -20205), (0x1c, -20205), (0x1e, 7931), (0x20, 9419), (0x21, -11102), (0x22, 8668), (0x24, 8668), (0x26, -8172), (0x28, -10502), (0x29, -1399), (0x2a, -20205), (0x2c, -20205), (0x2e, 7931), (0x30, -10502), (0x31, -1399), (0x32, -20205), (0x34, -20205), (0x36, 7931), (0x38, 1502), (0x39, 25687), (0x3a, -17232), (0x3c, -17232), (0x3e, -6996)]),
    (46236396000, PairScoredRow.ofMoment 0x3 [(0x0, 6584), (0x1, -23938), (0x2, 4314), (0x4, 4314), (0x6, -9), (0x8, 36532), (0x9, -20038), (0xa, 3905), (0xc, 3905), (0xe, -15823), (0x10, 36532), (0x11, -20038), (0x12, 3905), (0x14, 3905), (0x16, -15823), (0x18, -17356), (0x19, -5153), (0x1a, 514), (0x1c, 514), (0x1e, 3014), (0x20, 36532), (0x21, -20038), (0x22, 3905), (0x24, 3905), (0x26, -15823), (0x28, -17356), (0x29, -5153), (0x2a, 514), (0x2c, 514), (0x2e, 3014), (0x30, -17356), (0x31, -5153), (0x32, 514), (0x34, 514), (0x36, 3014), (0x38, -5971), (0x39, -26445), (0x3a, 14738), (0x3c, 14738), (0x3e, 33375)]),
    (355549936800, PairScoredRow.ofMoment 0x3 [(0x0, 13090), (0x1, 20066), (0x2, -20196), (0x4, -20196), (0x6, -38532), (0x8, 10456), (0x9, -24055), (0xa, 3652), (0xc, 3652), (0xe, -3477), (0x10, 10456), (0x11, -24055), (0x12, 3652), (0x14, 3652), (0x16, -3477), (0x18, 20791), (0x19, 3507), (0x1a, 294), (0x1c, 294), (0x1e, 13297), (0x20, 10456), (0x21, -24055), (0x22, 3652), (0x24, 3652), (0x26, -3477), (0x28, 20791), (0x29, 3507), (0x2a, 294), (0x2c, 294), (0x2e, 13297), (0x30, 20791), (0x31, 3507), (0x32, 294), (0x34, 294), (0x36, 13297), (0x38, 3590), (0x39, 44310), (0x3a, -5111), (0x3c, -5111), (0x3e, -32439)]),
    (115428940800, PairScoredRow.ofMoment 0x3 [(0x0, -34663), (0x1, -1652), (0x2, 2985), (0x4, 2985), (0x6, -38389), (0x8, -11004), (0x9, 1893), (0xa, -407), (0xc, -407), (0xe, 925), (0x10, -11004), (0x11, 1893), (0x12, -407), (0x14, -407), (0x16, 925), (0x18, -12476), (0x19, 3647), (0x1a, -13718), (0x1c, -13718), (0x1e, 27799), (0x20, -11004), (0x21, 1893), (0x22, -407), (0x24, -407), (0x26, 925), (0x28, -12476), (0x29, 3647), (0x2a, -13718), (0x2c, -13718), (0x2e, 27799), (0x30, -12476), (0x31, 3647), (0x32, -13718), (0x34, -13718), (0x36, 27799), (0x38, 1023), (0x39, 15636), (0x3a, -14390), (0x3c, -14390), (0x3e, 48089)]),
    (50896874400, PairScoredRow.ofMoment 0x3 [(0x0, 13762), (0x1, -34872), (0x2, 7213), (0x4, 7213), (0x6, -16512), (0x8, 38783), (0x9, -4133), (0xa, -5306), (0xc, -5306), (0xe, -25212), (0x10, 38783), (0x11, -4133), (0x12, -5306), (0x14, -5306), (0x16, -25212), (0x18, -7637), (0x19, 7603), (0x1a, -7334), (0x1c, -7334), (0x1e, -11731), (0x20, 38783), (0x21, -4133), (0x22, -5306), (0x24, -5306), (0x26, -25212), (0x28, -7637), (0x29, 7603), (0x2a, -7334), (0x2c, -7334), (0x2e, -11731), (0x30, -7637), (0x31, 7603), (0x32, -7334), (0x34, -7334), (0x36, -11731), (0x38, 1276), (0x39, 2211), (0x3a, -393), (0x3c, -393), (0x3e, 22078)]),
    (64544455200, PairScoredRow.ofMoment 0x3 [(0x0, -1597), (0x1, -11071), (0x2, -29007), (0x4, -29007), (0x6, -4431), (0x8, -4576), (0x9, 9357), (0xa, 7153), (0xc, 7153), (0xe, -3110), (0x10, -4576), (0x11, 9357), (0x12, 7153), (0x14, 7153), (0x16, -3110), (0x18, -3129), (0x19, -4695), (0x1a, -7666), (0x1c, -7666), (0x1e, -1701), (0x20, -4576), (0x21, 9357), (0x22, 7153), (0x24, 7153), (0x26, -3110), (0x28, -3129), (0x29, -4695), (0x2a, -7666), (0x2c, -7666), (0x2e, -1701), (0x30, -3129), (0x31, -4695), (0x32, -7666), (0x34, -7666), (0x36, -1701), (0x38, 8471), (0x39, 17718), (0x3a, 57161), (0x3c, 57161), (0x3e, 11560)])
  ]

private theorem pairDataCorrect9 : semanticRows9.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData9 := by rfl

theorem coreGroup9 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group9.group.evaluate B (degreePrunedRootSource B 6 0x3) = Erdos23Certificate103R1H8Core.g9 B := by
  change (EvaluatedRootGroup.prunedPair 0x3 semanticRows9).evaluate B _ = _
  exact core_pairScore 0x3 semanticRows9 B _ _ pairDataCorrect9

theorem corePinnedGroup9 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g9 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x3) Erdos23Certificate103R1H8Core.pairData9 v := by
  rw [← coreGroup9 B]
  change (EvaluatedRootGroup.prunedPair 0x3 semanticRows9).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x3 semanticRows9 B _ pivot pairDataCorrect9

private def semanticRows10 : List (ℕ × PairScoredRow 25 6 103 103 0xb) := [
    (296369448000000000000, PairScoredRow.ofUpper 0xb),
    (3933456000000000000, PairScoredRow.ofIntegerProfileGap 0xb (-7) (fun p => (p.testBit 1).toNat)),
    (233529456000000000000, PairScoredRow.ofIntegerProfileGap 0xb (-12) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 1).toNat)),
    (246399828000000000000, PairScoredRow.ofCut 0xb 0x3e 0x200020117 0x0),
    (62548257600, PairScoredRow.ofMoment 0xb [(0x0, -12825), (0x1, -1412), (0x2, -4426), (0x4, -4426), (0x6, 14638), (0x8, -4426), (0xa, 14638), (0xc, 14638), (0xe, -5253), (0x10, -25330), (0x11, -6263), (0x12, -21359), (0x14, -21359), (0x16, 25427), (0x18, -21359), (0x1a, 25427), (0x1c, 25427), (0x1e, 21493), (0x20, -25330), (0x21, -6263), (0x22, -21359), (0x24, -21359), (0x26, 25427), (0x28, -21359), (0x2a, 25427), (0x2c, 25427), (0x2e, 21493), (0x30, 532), (0x31, 5056), (0x32, -6012), (0x34, -6012), (0x36, 102), (0x38, -6012), (0x3a, 102), (0x3c, 102), (0x3e, 8242)]),
    (82719540000000000000, PairScoredRow.ofCut 0xb 0x1 0x5555555455545554 0x0),
    (92163300000000000000, PairScoredRow.ofCut 0xb 0x1 0x5557555455545440 0x0),
    (88800432000, PairScoredRow.ofMoment 0xb [(0x0, -17406), (0x1, 10933), (0x2, -7106), (0x4, -7106), (0x6, 7283), (0x8, -7106), (0xa, 7283), (0xc, 7283), (0xe, 40576), (0x10, 3514), (0x11, 5793), (0x12, 14311), (0x14, 14311), (0x16, -21502), (0x18, 14311), (0x1a, -21502), (0x1c, -21502), (0x1e, 5837), (0x20, 3514), (0x21, 5793), (0x22, 14311), (0x24, 14311), (0x26, -21502), (0x28, 14311), (0x2a, -21502), (0x2c, -21502), (0x2e, 5837), (0x30, -43411), (0x31, -21696), (0x32, -7633), (0x34, -7633), (0x36, 16421), (0x38, -7633), (0x3a, 16421), (0x3c, 16421), (0x3e, 10892)]),
    (98611003200, PairScoredRow.ofMoment 0xb [(0x0, 17725), (0x1, 6933), (0x2, -4908), (0x4, -4908), (0x6, -5520), (0x8, -4908), (0xa, -5520), (0xc, -5520), (0xe, -3496), (0x10, 50248), (0x11, 6058), (0x12, 10103), (0x14, 10103), (0x16, -2114), (0x18, 10103), (0x1a, -2114), (0x1c, -2114), (0x1e, -38008), (0x20, 50248), (0x21, 6058), (0x22, 10103), (0x24, 10103), (0x26, -2114), (0x28, 10103), (0x2a, -2114), (0x2c, -2114), (0x2e, -38008), (0x30, 7532), (0x31, -2015), (0x32, 8389), (0x34, 8389), (0x36, -23), (0x38, 8389), (0x3a, -23), (0x3c, -23), (0x3e, -23203)])
  ]

private theorem pairDataCorrect10 : semanticRows10.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData10 := by rfl

theorem coreGroup10 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group10.group.evaluate B (degreePrunedRootSource B 6 0xb) = Erdos23Certificate103R1H8Core.g10 B := by
  change (EvaluatedRootGroup.prunedPair 0xb semanticRows10).evaluate B _ = _
  exact core_pairScore 0xb semanticRows10 B _ _ pairDataCorrect10

theorem corePinnedGroup10 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g10 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xb) Erdos23Certificate103R1H8Core.pairData10 v := by
  rw [← coreGroup10 B]
  change (EvaluatedRootGroup.prunedPair 0xb semanticRows10).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xb semanticRows10 B _ pivot pairDataCorrect10

private def semanticRows11 : List (ℕ × PairScoredRow 25 6 103 103 0x4b) := [
    (1847598000000000000, PairScoredRow.ofLower 0x4b),
    (13390212000000000000, PairScoredRow.ofIntegerProfileGap 0x4b (-4) (fun p => (p.testBit 0).toNat)),
    (26726784000, PairScoredRow.ofMoment 0x4b [(0x0, -1646), (0x1, -2437), (0x2, 4726), (0x4, 4726), (0x6, -10288), (0x8, 4726), (0xa, -10288), (0xc, -10288), (0xe, -8582), (0x10, 4726), (0x12, -10288), (0x14, -10288), (0x16, -8582), (0x18, -10288), (0x1a, -8582), (0x1c, -8582), (0x1e, 61606), (0x20, -38019), (0x21, -21468), (0x22, 9215), (0x24, 9215), (0x26, 5632), (0x28, 9215), (0x2a, 5632), (0x2c, 5632), (0x2e, -11384), (0x30, 9215), (0x32, 5632), (0x34, 5632), (0x36, -11384), (0x38, 5632), (0x3a, -11384), (0x3c, -11384), (0x3e, 47143)]),
    (131598219600, PairScoredRow.ofMoment 0x4b [(0x0, -27385), (0x1, -7802), (0x2, 8091), (0x4, 8091), (0x6, -12259), (0x8, 8091), (0xa, -12259), (0xc, -12259), (0xe, -12007), (0x10, 8091), (0x12, -12259), (0x14, -12259), (0x16, -12007), (0x18, -12259), (0x1a, -12007), (0x1c, -12007), (0x1e, 23888), (0x20, -24647), (0x21, -219), (0x22, 1633), (0x24, 1633), (0x26, -7735), (0x28, 1633), (0x2a, -7735), (0x2c, -7735), (0x2e, -4758), (0x30, 1633), (0x32, -7735), (0x34, -7735), (0x36, -4758), (0x38, -7735), (0x3a, -4758), (0x3c, -4758), (0x3e, 76227)])
  ]

private theorem pairDataCorrect11 : semanticRows11.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData11 := by rfl

theorem coreGroup11 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group11.group.evaluate B (degreePrunedRootSource B 6 0x4b) = Erdos23Certificate103R1H8Core.g11 B := by
  change (EvaluatedRootGroup.prunedPair 0x4b semanticRows11).evaluate B _ = _
  exact core_pairScore 0x4b semanticRows11 B _ _ pairDataCorrect11

theorem corePinnedGroup11 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g11 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4b) Erdos23Certificate103R1H8Core.pairData11 v := by
  rw [← coreGroup11 B]
  change (EvaluatedRootGroup.prunedPair 0x4b semanticRows11).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4b semanticRows11 B _ pivot pairDataCorrect11

private def semanticRows12 : List (ℕ × PairScoredRow 25 6 103 103 0x4c) := [
    (243051192000000000000, PairScoredRow.ofLower 0x4c),
    (1840675464000000000000, PairScoredRow.ofIntegerProfileGap 0x4c (-6) (fun p => (p.testBit 0).toNat)),
    (399652992000000000000, PairScoredRow.ofIntegerProfileGap 0x4c (-6) (fun p => (p.testBit 1).toNat)),
    (5385672360000000000000, PairScoredRow.ofIntegerProfileGap 0x4c (-7) (fun p => (p.testBit 3).toNat)),
    (2326777848000000000000, PairScoredRow.ofIntegerProfileGap 0x4c (-8) (fun p => (p.testBit 5).toNat)),
    (157173508800, PairScoredRow.ofMoment 0x4c [(0x0, 6309), (0x1, 27199), (0x2, 23412), (0x3, 1399), (0x4, 23412), (0x5, 1399), (0x8, -21855), (0xa, -15981), (0xc, -15981), (0x10, -21855), (0x12, -15981), (0x14, -15981), (0x18, -3724), (0x1a, -29521), (0x1c, -29521), (0x20, -8821), (0x21, -7335), (0x22, -18935), (0x23, 34612), (0x24, -18935), (0x25, 34612), (0x28, 2609), (0x2a, 7703), (0x2c, 7703), (0x30, 2609), (0x32, 7703), (0x34, 7703), (0x38, -13684), (0x3a, -18756), (0x3c, -18756)]),
    (929954772000000000000, PairScoredRow.ofCut 0x4c 0x3 0x1515153015111110 0x0),
    (1775013174000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xa0004042f 0x0),
    (1291037097600, PairScoredRow.ofMoment 0x4c [(0x2, 14489), (0x3, 13210), (0x4, -14489), (0x5, -13210), (0xa, 5549), (0xc, -5549), (0x12, 5549), (0x14, -5549), (0x1a, -50000), (0x1c, 50000), (0x22, -33119), (0x23, -11332), (0x24, 33119), (0x25, 11332), (0x2a, 19497), (0x2c, -19497), (0x32, 19497), (0x34, -19497), (0x3a, -8268), (0x3c, 8268)]),
    (370031536800, PairScoredRow.ofMoment 0x4c [(0x2, -31050), (0x3, -30518), (0x4, 31050), (0x5, 30518), (0xa, -17692), (0xc, 17692), (0x12, -17692), (0x14, 17692), (0x1a, 26100), (0x1c, -26100), (0x22, 4822), (0x23, 9779), (0x24, -4822), (0x25, -9779), (0x2a, -23883), (0x2c, 23883), (0x32, -23883), (0x34, 23883), (0x3a, -23188), (0x3c, 23188)]),
    (1196255808000000000000, PairScoredRow.ofCut 0x4c 0x1a 0x1011113f00101032 0x0),
    (500405313600, PairScoredRow.ofMoment 0x4c [(0x0, 55111), (0x1, -16924), (0x2, 3010), (0x3, -10816), (0x4, 3010), (0x5, -10816), (0x8, 32917), (0xa, 9664), (0xc, 9664), (0x10, 32917), (0x12, 9664), (0x14, 9664), (0x18, 28551), (0x1a, 1421), (0x1c, 1421), (0x20, 8391), (0x21, -1367), (0x22, -3020), (0x23, -33735), (0x24, -3020), (0x25, -33735), (0x28, -7574), (0x2a, -2465), (0x2c, -2465), (0x30, -7574), (0x32, -2465), (0x34, -2465), (0x38, -392), (0x3a, -16713), (0x3c, -16713)]),
    (100448352000, PairScoredRow.ofMoment 0x4c [(0x2, 15082), (0x3, 2175), (0x4, -15082), (0x5, -2175), (0xa, -25958), (0xc, 25958), (0x12, -25958), (0x14, 25958), (0x1a, 31010), (0x1c, -31010), (0x22, -10562), (0x23, 1083), (0x24, 10562), (0x25, -1083), (0x2a, -21561), (0x2c, 21561), (0x32, -21561), (0x34, 21561), (0x3a, 37631), (0x3c, -37631)]),
    (675480096000000000000, PairScoredRow.ofCut 0x4c 0x1 0x1515153d15141400 0x0),
    (296831296800, PairScoredRow.ofMoment 0x4c [(0x0, -17253), (0x1, -18105), (0x2, -13069), (0x3, -3701), (0x4, -13069), (0x5, -3701), (0x8, 26982), (0xa, 13385), (0xc, 13385), (0x10, 26982), (0x12, 13385), (0x14, 13385), (0x18, 23192), (0x1a, 15746), (0x1c, 15746), (0x20, -24333), (0x21, -7978), (0x22, -14889), (0x23, -13629), (0x24, -14889), (0x25, -13629), (0x28, -9807), (0x2a, -24686), (0x2c, -24686), (0x30, -9807), (0x32, -24686), (0x34, -24686), (0x38, 21765), (0x3a, 24746), (0x3c, 24746)]),
    (138070497600, PairScoredRow.ofMoment 0x4c [(0x0, 11484), (0x1, -3577), (0x2, 4348), (0x3, -20172), (0x4, 4348), (0x5, -20172), (0x8, -12211), (0xa, 5122), (0xc, 5122), (0x10, -12211), (0x12, 5122), (0x14, 5122), (0x18, -1085), (0x1a, 11712), (0x1c, 11712), (0x20, 22394), (0x21, -65234), (0x22, -23960), (0x23, -2709), (0x24, -23960), (0x25, -2709), (0x28, -14997), (0x2a, 9683), (0x2c, 9683), (0x30, -14997), (0x32, 9683), (0x34, 9683), (0x38, 37519), (0x3a, 9295), (0x3c, 9295)]),
    (244305306000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xc0404042f 0x0),
    (1285596810000000000000, PairScoredRow.ofCut 0x4c 0x0 0x1514142a14141428 0x0),
    (143522503200, PairScoredRow.ofMoment 0x4c [(0x0, 21490), (0x1, 6956), (0x2, 25763), (0x3, -23683), (0x4, 25763), (0x5, -23683), (0x8, -9253), (0xa, 643), (0xc, 643), (0x10, -9253), (0x12, 643), (0x14, 643), (0x18, -41630), (0x1a, -26667), (0x1c, -26667), (0x20, 24947), (0x21, -16323), (0x22, -10432), (0x23, 27955), (0x24, -10432), (0x25, 27955), (0x28, -5595), (0x2a, -15019), (0x2c, -15019), (0x30, -5595), (0x32, -15019), (0x34, -15019), (0x38, 8514), (0x3a, 1672), (0x3c, 1672)]),
    (43227475200, PairScoredRow.ofMoment 0x4c [(0x0, -45715), (0x1, 9448), (0x2, -3521), (0x3, 2771), (0x4, -3521), (0x5, 2771), (0x8, -25874), (0xa, -13436), (0xc, -13436), (0x10, -25874), (0x12, -13436), (0x14, -13436), (0x18, -11427), (0x1a, 19370), (0x1c, 19370), (0x20, 3071), (0x21, 14724), (0x22, 7933), (0x23, 42849), (0x24, 7933), (0x25, 42849), (0x28, 11211), (0x2a, 9537), (0x2c, 9537), (0x30, 11211), (0x32, 9537), (0x34, 9537), (0x38, 917), (0x3a, -9962), (0x3c, -9962)]),
    (807031569600, PairScoredRow.ofMoment 0x4c [(0x2, -17315), (0x3, -13341), (0x4, 17315), (0x5, 13341), (0xa, 4503), (0xc, -4503), (0x12, 4503), (0x14, -4503), (0x1a, -29503), (0x1c, 29503), (0x22, -51833), (0x23, -8452), (0x24, 51833), (0x25, 8452), (0x2a, 11703), (0x2c, -11703), (0x32, 11703), (0x34, -11703), (0x3a, -24067), (0x3c, 24067)])
  ]

private theorem pairDataCorrect12 : semanticRows12.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData12 := by rfl

theorem coreGroup12 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group12.group.evaluate B (degreePrunedRootSource B 6 0x4c) = Erdos23Certificate103R1H8Core.g12 B := by
  change (EvaluatedRootGroup.prunedPair 0x4c semanticRows12).evaluate B _ = _
  exact core_pairScore 0x4c semanticRows12 B _ _ pairDataCorrect12

theorem corePinnedGroup12 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g12 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4c) Erdos23Certificate103R1H8Core.pairData12 v := by
  rw [← coreGroup12 B]
  change (EvaluatedRootGroup.prunedPair 0x4c semanticRows12).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4c semanticRows12 B _ pivot pairDataCorrect12

private def semanticRows13 : List (ℕ × PairScoredRow 25 6 103 103 0xd) := [
    (2223524628000000000000, PairScoredRow.ofLower 0xd),
    (3966847056000000000000, PairScoredRow.ofIntegerProfileGap 0xd (-8) (fun p => (p.testBit 4).toNat)),
    (206123058000000000000, PairScoredRow.ofCut 0xd 0xa 0x1137113310330032 0x0),
    (215655624000000000000, PairScoredRow.ofCut 0xd 0x3e 0x300030137 0x0),
    (856770062400, PairScoredRow.ofMoment 0xd [(0x1, -9916), (0x2, 9916), (0x4, 10941), (0x5, 13748), (0x8, -10941), (0xa, -13748), (0x11, 10548), (0x12, -10548), (0x14, 7639), (0x15, 28817), (0x18, -7639), (0x1a, -28817), (0x21, 10548), (0x22, -10548), (0x24, 7639), (0x25, 28817), (0x28, -7639), (0x2a, -28817), (0x31, -21433), (0x32, 21433), (0x34, 6274), (0x35, -45762), (0x38, -6274), (0x3a, 45762)]),
    (357200337600, PairScoredRow.ofMoment 0xd [(0x0, -7051), (0x1, -9474), (0x2, -9474), (0x4, -12900), (0x5, 20869), (0x8, -12900), (0xa, 20869), (0xc, -46537), (0x10, 1851), (0x11, 1094), (0x12, 1094), (0x14, 4178), (0x15, -133), (0x18, 4178), (0x1a, -133), (0x1c, 24907), (0x20, 1851), (0x21, 1094), (0x22, 1094), (0x24, 4178), (0x25, -133), (0x28, 4178), (0x2a, -133), (0x2c, 24907), (0x30, 8930), (0x31, 41639), (0x32, 41639), (0x34, -11945), (0x35, -19603), (0x38, -11945), (0x3a, -19603), (0x3c, 21855)]),
    (489099672000, PairScoredRow.ofMoment 0xd [(0x10, -20638), (0x11, -21685), (0x12, -21685), (0x14, -31494), (0x15, -26459), (0x18, -31494), (0x1a, -26459), (0x1c, -15799), (0x20, 20638), (0x21, 21685), (0x22, 21685), (0x24, 31494), (0x25, 26459), (0x28, 31494), (0x2a, 26459), (0x2c, 15799)]),
    (465109552800, PairScoredRow.ofMoment 0xd [(0x1, -16199), (0x2, 16199), (0x4, 480), (0x5, -2276), (0x8, -480), (0xa, 2276), (0x11, 7822), (0x12, -7822), (0x14, 24904), (0x15, 32860), (0x18, -24904), (0x1a, -32860), (0x21, 7822), (0x22, -7822), (0x24, 24904), (0x25, 32860), (0x28, -24904), (0x2a, -32860), (0x31, -11292), (0x32, 11292), (0x34, -3149), (0x35, -32748), (0x38, 3149), (0x3a, 32748)]),
    (1061503113600, PairScoredRow.ofMoment 0xd [(0x0, 36170), (0x1, 29184), (0x2, 29184), (0x4, 8561), (0x5, 9381), (0x8, 8561), (0xa, 9381), (0xc, 13230), (0x10, -7054), (0x11, -7915), (0x12, -7915), (0x14, 6901), (0x15, -3744), (0x18, 6901), (0x1a, -3744), (0x1c, 2938), (0x20, -7054), (0x21, -7915), (0x22, -7915), (0x24, 6901), (0x25, -3744), (0x28, 6901), (0x2a, -3744), (0x2c, 2938), (0x30, -13157), (0x31, -13385), (0x32, -13385), (0x34, -21071), (0x35, -25463), (0x38, -21071), (0x3a, -25463), (0x3c, -56221)]),
    (250693732800, PairScoredRow.ofMoment 0xd [(0x1, -33261), (0x2, 33261), (0x4, -22944), (0x5, 17357), (0x8, 22944), (0xa, -17357), (0x11, 25850), (0x12, -25850), (0x14, -11321), (0x15, 12377), (0x18, 11321), (0x1a, -12377), (0x21, 25850), (0x22, -25850), (0x24, -11321), (0x25, 12377), (0x28, 11321), (0x2a, -12377), (0x31, 19919), (0x32, -19919), (0x34, -2114), (0x35, -27670), (0x38, 2114), (0x3a, 27670)]),
    (97219137600, PairScoredRow.ofMoment 0xd [(0x1, 15765), (0x2, -15765), (0x4, 15040), (0x5, 14708), (0x8, -15040), (0xa, -14708), (0x11, 24321), (0x12, -24321), (0x14, -14373), (0x15, 8093), (0x18, 14373), (0x1a, -8093), (0x21, 24321), (0x22, -24321), (0x24, -14373), (0x25, 8093), (0x28, 14373), (0x2a, -8093), (0x31, 7126), (0x32, -7126), (0x34, 20853), (0x35, 45784), (0x38, -20853), (0x3a, -45784)]),
    (103095345600, PairScoredRow.ofMoment 0xd [(0x1, -25271), (0x2, 25271), (0x4, -22689), (0x5, -46361), (0x8, 22689), (0xa, 46361), (0x11, -19596), (0x12, 19596), (0x14, 2794), (0x15, -5077), (0x18, -2794), (0x1a, 5077), (0x21, -19596), (0x22, 19596), (0x24, 2794), (0x25, -5077), (0x28, -2794), (0x2a, 5077), (0x31, 27126), (0x32, -27126), (0x34, 1873), (0x35, 11081), (0x38, -1873), (0x3a, -11081)]),
    (360921708000, PairScoredRow.ofMoment 0xd [(0x0, 43955), (0x1, 13804), (0x2, 13804), (0x4, 15821), (0x5, 7114), (0x8, 15821), (0xa, 7114), (0xc, -4159), (0x10, -2512), (0x11, -18654), (0x12, -18654), (0x14, -10416), (0x15, 660), (0x18, -10416), (0x1a, 660), (0x1c, 27441), (0x20, -2512), (0x21, -18654), (0x22, -18654), (0x24, -10416), (0x25, 660), (0x28, -10416), (0x2a, 660), (0x2c, 27441), (0x30, 17017), (0x31, 7592), (0x32, 7592), (0x34, -2653), (0x35, -36863), (0x38, -2653), (0x3a, -36863), (0x3c, -24183)]),
    (342592401600, PairScoredRow.ofMoment 0xd [(0x0, 1439), (0x1, 7529), (0x2, 7529), (0x4, 21939), (0x5, -7035), (0x8, 21939), (0xa, -7035), (0xc, -9353), (0x10, -3287), (0x11, 11960), (0x12, 11960), (0x14, -6485), (0x15, 3318), (0x18, -6485), (0x1a, 3318), (0x1c, -31505), (0x20, -3287), (0x21, 11960), (0x22, 11960), (0x24, -6485), (0x25, 3318), (0x28, -6485), (0x2a, 3318), (0x2c, -31505), (0x30, 62482), (0x31, -6641), (0x32, -6641), (0x34, 29183), (0x35, -3405), (0x38, 29183), (0x3a, -3405), (0x3c, -15018)])
  ]

private theorem pairDataCorrect13 : semanticRows13.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData13 := by rfl

theorem coreGroup13 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group13.group.evaluate B (degreePrunedRootSource B 6 0xd) = Erdos23Certificate103R1H8Core.g13 B := by
  change (EvaluatedRootGroup.prunedPair 0xd semanticRows13).evaluate B _ = _
  exact core_pairScore 0xd semanticRows13 B _ _ pairDataCorrect13

theorem corePinnedGroup13 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g13 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xd) Erdos23Certificate103R1H8Core.pairData13 v := by
  rw [← coreGroup13 B]
  change (EvaluatedRootGroup.prunedPair 0xd semanticRows13).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xd semanticRows13 B _ pivot pairDataCorrect13

private def semanticRows14 : List (ℕ × PairScoredRow 25 6 103 103 0x4d) := [
    (2346271848000000000000, PairScoredRow.ofLower 0x4d),
    (292098096000000000000, PairScoredRow.ofIntegerProfileGap 0x4d (-7) (fun p => (p.testBit 2).toNat)),
    (13009203936000000000000, PairScoredRow.ofIntegerProfileGap 0x4d (-7) (fun p => (p.testBit 3).toNat)),
    (114468768000000000000, PairScoredRow.ofIntegerProfileGap 0x4d (-12) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 3).toNat)),
    (2131214040000000000000, PairScoredRow.ofCut 0x4d 0x3e 0x200010127 0x0),
    (1529474558400, PairScoredRow.ofMoment 0x4d [(0x0, 30395), (0x1, 26585), (0x2, 1961), (0x4, 20790), (0x5, -4953), (0x8, 1180), (0xa, 7823), (0xc, -8017), (0x10, 1180), (0x12, 7823), (0x14, -8017), (0x18, 9937), (0x1a, -17310), (0x1c, 44086), (0x20, -4322), (0x21, -26408), (0x22, -18722), (0x24, 8064), (0x25, -13013), (0x28, -526), (0x2a, 30679), (0x2c, -10498), (0x30, -526), (0x32, 30679), (0x34, -10498), (0x38, 2265), (0x3a, -36781), (0x3c, -23470)]),
    (743475168000000000000, PairScoredRow.ofCut 0x4d 0x1c 0x404043700040406 0x0),
    (550822464000000000000, PairScoredRow.ofCut 0x4d 0x5 0x1515150515050504 0x0),
    (248359075200, PairScoredRow.ofMoment 0x4d [(0x0, -6229), (0x1, -2012), (0x2, -15682), (0x4, -18121), (0x5, 27880), (0x8, 9685), (0xa, 7975), (0xc, -18192), (0x10, 9685), (0x12, 7975), (0x14, -18192), (0x18, -21699), (0x1a, -46947), (0x1c, 5938), (0x20, 8789), (0x21, 33122), (0x22, -3805), (0x24, 9878), (0x25, 25776), (0x28, -3258), (0x2a, -11927), (0x2c, -31720), (0x30, -3258), (0x32, -11927), (0x34, -31720), (0x38, -9222), (0x3a, -14210), (0x3c, 19051)]),
    (1246329396000000000000, PairScoredRow.ofCut 0x4d 0x5 0x1505050415050504 0x0),
    (195459926400, PairScoredRow.ofMoment 0x4d [(0x0, -20292), (0x1, -33831), (0x2, 311), (0x4, -8816), (0x5, 16590), (0x8, -4654), (0xa, -9056), (0xc, 5940), (0x10, -4654), (0x12, -9056), (0x14, 5940), (0x18, -6428), (0x1a, -44889), (0x1c, 425), (0x20, 9044), (0x21, 31349), (0x22, -20534), (0x24, 18651), (0x25, 48579), (0x28, -8195), (0x2a, -22850), (0x2c, -1882), (0x30, -8195), (0x32, -22850), (0x34, -1882), (0x38, -2498), (0x3a, 16139), (0x3c, 10483)]),
    (559074657600, PairScoredRow.ofMoment 0x4d [(0x0, -13009), (0x1, -13458), (0x2, -2817), (0x4, 15797), (0x5, 1934), (0x8, -4752), (0xa, -10392), (0xc, 23931), (0x10, -4752), (0x12, -10392), (0x14, 23931), (0x18, -32682), (0x1a, 25539), (0x1c, -34518), (0x20, 8459), (0x21, -10728), (0x22, 55723), (0x24, -11333), (0x25, 9813), (0x28, 13087), (0x2a, -21248), (0x2c, 7055), (0x30, 13087), (0x32, -21248), (0x34, 7055), (0x38, 2514), (0x3a, 6550), (0x3c, 12622)]),
    (269794310400, PairScoredRow.ofMoment 0x4d [(0x0, -1740), (0x1, -16999), (0x2, 851), (0x4, 30862), (0x5, 14234), (0x8, -20443), (0xa, -23019), (0xc, 9359), (0x10, -20443), (0x12, -23019), (0x14, 9359), (0x18, 19383), (0x1a, -149), (0x1c, 20374), (0x20, 1627), (0x21, -11002), (0x22, -13361), (0x24, -4201), (0x25, 9445), (0x28, 13171), (0x2a, 17196), (0x2c, 41927), (0x30, 13171), (0x32, 17196), (0x34, 41927), (0x38, -19602), (0x3a, -19497), (0x3c, -7947)])
  ]

private theorem pairDataCorrect14 : semanticRows14.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData14 := by rfl

theorem coreGroup14 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group14.group.evaluate B (degreePrunedRootSource B 6 0x4d) = Erdos23Certificate103R1H8Core.g14 B := by
  change (EvaluatedRootGroup.prunedPair 0x4d semanticRows14).evaluate B _ = _
  exact core_pairScore 0x4d semanticRows14 B _ _ pairDataCorrect14

theorem corePinnedGroup14 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g14 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4d) Erdos23Certificate103R1H8Core.pairData14 v := by
  rw [← coreGroup14 B]
  change (EvaluatedRootGroup.prunedPair 0x4d semanticRows14).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4d semanticRows14 B _ pivot pairDataCorrect14

private def semanticRows15 : List (ℕ × PairScoredRow 25 6 103 103 0x44d) := [
    (237740160000000000000, PairScoredRow.ofLower 0x44d),
    (349384464000000000000, PairScoredRow.ofIntegerProfileGap 0x44d (-7) (fun p => (p.testBit 3).toNat)),
    (735850848000000000000, PairScoredRow.ofCut 0x44d 0x3a 0x10101010101033 0x0),
    (357150456000, PairScoredRow.ofMoment 0x44d [(0x0, 8469), (0x1, 6414), (0x2, 23785), (0x4, 33232), (0x5, 12655), (0x8, 13933), (0xa, 18042), (0xc, 10771), (0x10, 13933), (0x12, 18042), (0x14, 10771), (0x18, -17290), (0x1a, -21559), (0x1c, -32071), (0x20, 13933), (0x22, 18042), (0x24, 10771), (0x28, -17290), (0x2a, -21559), (0x2c, -32071), (0x30, -17290), (0x32, -21559), (0x34, -32071), (0x38, 2591), (0x3a, -17098), (0x3c, -21773)])
  ]

private theorem pairDataCorrect15 : semanticRows15.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData15 := by rfl

theorem coreGroup15 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group15.group.evaluate B (degreePrunedRootSource B 6 0x44d) = Erdos23Certificate103R1H8Core.g15 B := by
  change (EvaluatedRootGroup.prunedPair 0x44d semanticRows15).evaluate B _ = _
  exact core_pairScore 0x44d semanticRows15 B _ _ pairDataCorrect15

theorem corePinnedGroup15 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g15 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x44d) Erdos23Certificate103R1H8Core.pairData15 v := by
  rw [← coreGroup15 B]
  change (EvaluatedRootGroup.prunedPair 0x44d semanticRows15).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x44d semanticRows15 B _ pivot pairDataCorrect15

private def semanticRows16 : List (ℕ × PairScoredRow 25 6 103 103 0x56) := [
    (370801872000000000000, PairScoredRow.ofUpper 0x56),
    (1084958064000000000000, PairScoredRow.ofIntegerProfileGap 0x56 (-6) (fun p => (p.testBit 2).toNat)),
    (4946745456000000000000, PairScoredRow.ofIntegerProfileGap 0x56 (-7) (fun p => (p.testBit 3).toNat)),
    (457927056000000000000, PairScoredRow.ofIntegerProfileGap 0x56 (-8) (fun p => (p.testBit 5).toNat)),
    (196928388000000000000, PairScoredRow.ofCut 0x56 0x3b 0x10101100111117 0x0),
    (616997908800, PairScoredRow.ofMoment 0x56 [(0x0, -8200), (0x1, 8143), (0x2, 8143), (0x3, -35827), (0x4, -20955), (0x8, -1327), (0x9, -4997), (0xc, 33736), (0x10, -1327), (0x12, -4997), (0x14, 33736), (0x18, 8765), (0x1c, 6504), (0x20, 27965), (0x21, -12278), (0x22, -12278), (0x23, -8590), (0x24, 53584), (0x28, -18812), (0x29, 5305), (0x2c, 13922), (0x30, -18812), (0x32, 5305), (0x34, 13922), (0x38, 16529), (0x3c, -13233)]),
    (394252804800, PairScoredRow.ofMoment 0x56 [(0x0, 23284), (0x1, 18070), (0x2, 18070), (0x3, 19571), (0x4, -29879), (0x8, -11391), (0x9, -9262), (0xc, 7505), (0x10, -11391), (0x12, -9262), (0x14, 7505), (0x18, -9531), (0x1c, -1815), (0x20, -14596), (0x21, 11935), (0x22, 11935), (0x23, -6891), (0x24, 29951), (0x28, -15060), (0x29, 16681), (0x2c, -4833), (0x30, -15060), (0x32, 16681), (0x34, -4833), (0x38, 29462), (0x3c, -59362)]),
    (34168291200, PairScoredRow.ofMoment 0x56 [(0x0, -16736), (0x1, -5636), (0x2, -5636), (0x3, 10865), (0x4, -19513), (0x8, -12330), (0x9, -17937), (0xc, 27305), (0x10, -12330), (0x12, -17937), (0x14, 27305), (0x18, -4267), (0x1c, 10258), (0x20, 4116), (0x21, 14597), (0x22, 14597), (0x23, -2563), (0x24, 31836), (0x28, -38554), (0x29, 26839), (0x2c, 5033), (0x30, -38554), (0x32, 26839), (0x34, 5033), (0x38, 3709), (0x3c, -25580)]),
    (497152843200, PairScoredRow.ofMoment 0x56 [(0x0, -85), (0x1, 26308), (0x2, 26308), (0x3, -21303), (0x4, -6661), (0x8, -8057), (0x9, 3444), (0xc, 5541), (0x10, -8057), (0x12, 3444), (0x14, 5541), (0x18, 6201), (0x1c, -53730), (0x20, 37596), (0x21, 3474), (0x22, 3474), (0x23, 38310), (0x24, 2239), (0x28, -11717), (0x29, -19819), (0x2c, 20044), (0x30, -11717), (0x32, -19819), (0x34, 20044), (0x38, 8406), (0x3c, -11519)]),
    (2156036126400, PairScoredRow.ofMoment 0x56 [(0x0, -5629), (0x1, 7234), (0x2, 7234), (0x3, -13905), (0x4, -14826), (0x8, 24706), (0x9, 27855), (0xc, 21403), (0x10, 24706), (0x12, 27855), (0x14, 21403), (0x18, -3831), (0x1c, 8427), (0x20, -2899), (0x21, -23866), (0x22, -23866), (0x23, -15613), (0x24, 14421), (0x28, -26208), (0x29, -21436), (0x2c, -24709), (0x30, -26208), (0x32, -21436), (0x34, -24709), (0x38, 20574), (0x3c, 11817)]),
    (329628052800, PairScoredRow.ofMoment 0x56 [(0x1, -17595), (0x2, 17595), (0x8, 3874), (0x9, 7336), (0xc, -33052), (0x10, -3874), (0x12, -7336), (0x14, 33052), (0x21, 18169), (0x22, -18169), (0x28, 19655), (0x29, -26922), (0x2c, 45693), (0x30, -19655), (0x32, 26922), (0x34, -45693)]),
    (358910532000000000000, PairScoredRow.ofCut 0x56 0x3b 0x10101010111017 0x0),
    (250563715200, PairScoredRow.ofMoment 0x56 [(0x0, -17211), (0x1, -8683), (0x2, -8683), (0x3, -8885), (0x4, -24959), (0x8, 8489), (0x9, 35706), (0xc, -18871), (0x10, 8489), (0x12, 35706), (0x14, -18871), (0x18, -8957), (0x1c, -9721), (0x20, -9692), (0x21, -16790), (0x22, -16790), (0x23, -2119), (0x24, 44414), (0x28, -7367), (0x29, -8474), (0x2c, -16034), (0x30, -7367), (0x32, -8474), (0x34, -16034), (0x38, -6849), (0x3c, 42686)]),
    (845012916000000000000, PairScoredRow.ofCut 0x56 0x9 0x1015111d10150014 0x0),
    (106303017600, PairScoredRow.ofMoment 0x56 [(0x0, 54587), (0x1, 16615), (0x2, 16615), (0x3, 45311), (0x4, 10114), (0x8, -4918), (0x9, -644), (0xc, -14941), (0x10, -4918), (0x12, -644), (0x14, -14941), (0x18, -13733), (0x1c, -27965), (0x20, -6986), (0x21, 5514), (0x22, 5514), (0x23, -16381), (0x24, -15146), (0x28, -9618), (0x29, -14526), (0x2c, 401), (0x30, -9618), (0x32, -14526), (0x34, 401), (0x38, 10942), (0x3c, -38884)]),
    (288178920000, PairScoredRow.ofMoment 0x56 [(0x0, -12852), (0x1, 36148), (0x2, 36148), (0x3, -11533), (0x4, -33713), (0x8, -6669), (0x9, 11453), (0xc, 23155), (0x10, -6669), (0x12, 11453), (0x14, 23155), (0x18, 9842), (0x1c, 9089), (0x20, -18304), (0x21, -27158), (0x22, -27158), (0x23, 8797), (0x24, -13263), (0x28, 951), (0x29, -10245), (0x2c, 23673), (0x30, 951), (0x32, -10245), (0x34, 23673), (0x38, 1025), (0x3c, -30850)]),
    (1287967910400, PairScoredRow.ofMoment 0x56 [(0x0, 8093), (0x1, 1808), (0x2, 1808), (0x3, -20973), (0x4, 35984), (0x8, -10997), (0x9, -22947), (0xc, 11726), (0x10, -10997), (0x12, -22947), (0x14, 11726), (0x18, 31676), (0x1c, -29171), (0x20, 22627), (0x21, 15899), (0x22, 15899), (0x23, 18993), (0x24, -16078), (0x28, -686), (0x29, -15414), (0x2c, 33636), (0x30, -686), (0x32, -15414), (0x34, 33636), (0x38, -17988), (0x3c, 8342)])
  ]

private theorem pairDataCorrect16 : semanticRows16.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData16 := by rfl

theorem coreGroup16 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group16.group.evaluate B (degreePrunedRootSource B 6 0x56) = Erdos23Certificate103R1H8Core.g16 B := by
  change (EvaluatedRootGroup.prunedPair 0x56 semanticRows16).evaluate B _ = _
  exact core_pairScore 0x56 semanticRows16 B _ _ pairDataCorrect16

theorem corePinnedGroup16 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g16 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x56) Erdos23Certificate103R1H8Core.pairData16 v := by
  rw [← coreGroup16 B]
  change (EvaluatedRootGroup.prunedPair 0x56 semanticRows16).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x56 semanticRows16 B _ pivot pairDataCorrect16

private def semanticRows17 : List (ℕ × PairScoredRow 25 6 103 103 0x5e) := [
    (730245240000000000000, PairScoredRow.ofLower 0x5e),
    (443475504000000000000, PairScoredRow.ofIntegerProfileGap 0x5e (-5) (fun p => (p.testBit 0).toNat)),
    (6077397456000000000000, PairScoredRow.ofIntegerProfileGap 0x5e (-6) (fun p => (p.testBit 2).toNat)),
    (643302000000000000000, PairScoredRow.ofIntegerProfileGap 0x5e (-7) (fun p => (p.testBit 4).toNat)),
    (473093388000000000000, PairScoredRow.ofCut 0x5e 0x12 0x1110111b00001112 0x0),
    (2305256472000000000000, PairScoredRow.ofCut 0x5e 0x3c 0xc0004000f 0x0),
    (1366615512000, PairScoredRow.ofMoment 0x5e [(0x4, 37583), (0x8, -37583), (0x14, 27203), (0x18, -27203), (0x24, 28040), (0x28, -28040), (0x34, 45402), (0x38, -45402)]),
    (737748720000, PairScoredRow.ofMoment 0x5e [(0x0, 7999), (0x1, 29309), (0x2, -147), (0x3, -31245), (0x4, -17604), (0x8, -17604), (0xc, 17359), (0x10, -31163), (0x12, -7037), (0x14, -309), (0x18, -309), (0x1c, -4789), (0x20, -1570), (0x21, -11965), (0x22, 378), (0x23, 36656), (0x24, 15062), (0x28, 15062), (0x2c, 1304), (0x30, 22706), (0x32, -17218), (0x34, 31282), (0x38, 31282), (0x3c, -37707)]),
    (37654502400, PairScoredRow.ofMoment 0x5e [(0x0, -24011), (0x1, 7764), (0x2, -28243), (0x3, 22719), (0x4, 7045), (0x8, 7045), (0xc, 1425), (0x10, 7935), (0x12, -17399), (0x14, -5198), (0x18, -5198), (0x1c, -9235), (0x20, -76), (0x21, 41992), (0x22, -23800), (0x23, 11863), (0x24, -15444), (0x28, -15444), (0x2c, -7018), (0x30, -31022), (0x32, -22756), (0x34, -27575), (0x38, -27575), (0x3c, 38017)]),
    (426239596800, PairScoredRow.ofMoment 0x5e [(0x0, -17919), (0x1, -771), (0x2, 7209), (0x3, -17126), (0x4, -32405), (0x8, -32405), (0xc, 6325), (0x10, -28398), (0x12, 16035), (0x14, 2249), (0x18, 2249), (0x1c, 1235), (0x20, -23237), (0x21, -17482), (0x22, 14455), (0x23, 45914), (0x24, 3078), (0x28, 3078), (0x2c, 26), (0x30, -1261), (0x32, 12070), (0x34, 34246), (0x38, 34246), (0x3c, -21051)]),
    (439017876000000000000, PairScoredRow.ofCut 0x5e 0x3e 0x20001111b 0x0),
    (301243939200, PairScoredRow.ofMoment 0x5e [(0x0, 39241), (0x1, 1697), (0x2, -7449), (0x3, -7901), (0x4, 21047), (0x8, 21047), (0xc, 26897), (0x10, -9292), (0x12, 18205), (0x14, -22124), (0x18, -22124), (0x1c, -35925), (0x20, -10513), (0x21, 25114), (0x22, -8910), (0x23, -24979), (0x24, 2658), (0x28, 2658), (0x2c, -16511), (0x30, -1782), (0x32, -46314), (0x34, 4457), (0x38, 4457), (0x3c, 11111)]),
    (37142568000000000000, PairScoredRow.ofCut 0x5e 0xc 0x1115011f0005000c 0x0),
    (7351113600, PairScoredRow.ofMoment 0x5e [(0x0, 50682), (0x1, 37916), (0x2, -10137), (0x3, -42589), (0x4, -4813), (0x8, -4813), (0xc, -37897), (0x10, -18838), (0x12, 18120), (0x14, 766), (0x18, 766), (0x1c, -15092), (0x20, 5535), (0x21, -10630), (0x22, -10622), (0x23, -15651), (0x24, 3805), (0x28, 3805), (0x2c, 25582), (0x30, 4901), (0x32, 3698), (0x34, 7333), (0x38, 7333), (0x3c, -18774)]),
    (287691120000, PairScoredRow.ofMoment 0x5e [(0x0, -7679), (0x1, 19022), (0x2, 15615), (0x3, 24757), (0x4, -20656), (0x8, -20656), (0xc, -11753), (0x10, -29054), (0x12, -10513), (0x14, -24490), (0x18, -24490), (0x1c, -14702), (0x20, -48359), (0x21, -710), (0x22, 17991), (0x23, 41169), (0x24, 9024), (0x28, 9024), (0x2c, 7000), (0x30, 4315), (0x32, 11553), (0x34, 310), (0x38, 310), (0x3c, -25277)]),
    (951677812800, PairScoredRow.ofMoment 0x5e [(0x0, -41450), (0x1, -8551), (0x2, -11582), (0x3, -12717), (0x4, -20642), (0x8, -20642), (0xc, -11983), (0x10, 17844), (0x12, 3514), (0x14, 26492), (0x18, 26492), (0x1c, -31214), (0x20, 1185), (0x21, 15493), (0x22, 2668), (0x23, 30350), (0x24, -25181), (0x28, -25181), (0x2c, 6508), (0x30, -3176), (0x32, -5679), (0x34, 4984), (0x38, 4984), (0x3c, 40449)]),
    (361915272000, PairScoredRow.ofMoment 0x5e [(0x0, -9485), (0x1, -8616), (0x2, 1117), (0x3, -5190), (0x4, 28262), (0x8, 28262), (0xc, 30403), (0x10, -248), (0x12, -3435), (0x14, 23108), (0x18, 23108), (0x1c, 35521), (0x20, -7082), (0x21, -26476), (0x22, -13752), (0x23, -11377), (0x24, -21338), (0x28, -21338), (0x2c, -816), (0x30, -4979), (0x32, -35137), (0x34, -26557), (0x38, -26557), (0x3c, 17126)])
  ]

private theorem pairDataCorrect17 : semanticRows17.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData17 := by rfl

theorem coreGroup17 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group17.group.evaluate B (degreePrunedRootSource B 6 0x5e) = Erdos23Certificate103R1H8Core.g17 B := by
  change (EvaluatedRootGroup.prunedPair 0x5e semanticRows17).evaluate B _ = _
  exact core_pairScore 0x5e semanticRows17 B _ _ pairDataCorrect17

theorem corePinnedGroup17 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g17 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x5e) Erdos23Certificate103R1H8Core.pairData17 v := by
  rw [← coreGroup17 B]
  change (EvaluatedRootGroup.prunedPair 0x5e semanticRows17).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x5e semanticRows17 B _ pivot pairDataCorrect17

private def semanticRows18 : List (ℕ × PairScoredRow 25 6 103 103 0x454) := [
    (496057320000000000000, PairScoredRow.ofUpper 0x454),
    (954439236000000000000, PairScoredRow.ofIntegerProfileGap 0x454 (-7) (fun p => (p.testBit 2).toNat)),
    (1650959856000000000000, PairScoredRow.ofIntegerProfileGap 0x454 (-13) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 4).toNat)),
    (309954600000000000000, PairScoredRow.ofIntegerProfileGap 0x454 (-3) (fun p => (p.testBit 2 && p.testBit 4).toNat)),
    (22958197200, PairScoredRow.ofMoment 0x454 [(0x0, 37443), (0x1, -8655), (0x2, -8655), (0x3, -55306), (0x4, 21324), (0x5, -2084), (0x8, 21324), (0x9, -2084), (0xc, 21610), (0xd, 18876), (0x10, 21324), (0x12, -2084), (0x14, -12978), (0x18, -12978), (0x1c, 7067), (0x20, 21324), (0x22, -2084), (0x24, -12978), (0x28, -12978), (0x2c, 7067), (0x30, 21610), (0x32, 18876), (0x34, 7067), (0x38, 7067), (0x3c, -32142)]),
    (1924658865000000000000, PairScoredRow.ofCut 0x454 0x32 0x1000111011103332 0x0),
    (859565187000000000000, PairScoredRow.ofCut 0x454 0x3f 0x1000100011117 0x0),
    (1446773202000000000000, PairScoredRow.ofCut 0x454 0x3 0x1115111511151110 0x0),
    (135458971200, PairScoredRow.ofMoment 0x454 [(0x1, 21107), (0x2, -21107), (0x4, -692), (0x5, 17427), (0x8, -692), (0x9, 17427), (0xc, 1166), (0xd, -44212), (0x10, 692), (0x12, -17427), (0x1c, 31544), (0x20, 692), (0x22, -17427), (0x2c, 31544), (0x30, -1166), (0x32, 44212), (0x34, -31544), (0x38, -31544)]),
    (144764218800, PairScoredRow.ofMoment 0x454 [(0x0, 43078), (0x1, 17988), (0x2, 17988), (0x3, -23874), (0x4, 28086), (0x5, -380), (0x8, 28086), (0x9, -380), (0xc, -27670), (0xd, -20346), (0x10, 28086), (0x12, -380), (0x14, 8576), (0x18, 8576), (0x1c, 15854), (0x20, 28086), (0x22, -380), (0x24, 8576), (0x28, 8576), (0x2c, 15854), (0x30, -27670), (0x32, -20346), (0x34, 15854), (0x38, 15854), (0x3c, -10608)]),
    (2685189805200, PairScoredRow.ofMoment 0x454 [(0x4, -22697), (0x5, -35684), (0x8, 22697), (0x9, 35684), (0x10, -5812), (0x12, -9138), (0x14, -46355), (0x18, 27455), (0x1c, -3435), (0x20, 5812), (0x22, 9138), (0x24, -27455), (0x28, 46355), (0x2c, 3435), (0x34, -13412), (0x38, 13412)]),
    (495824317200, PairScoredRow.ofMoment 0x454 [(0x0, -3852), (0x1, 31326), (0x2, 31326), (0x3, 60295), (0x4, -24802), (0x5, -15264), (0x8, -24802), (0x9, -15264), (0xc, -7858), (0xd, 239), (0x10, -24802), (0x12, -15264), (0x14, -4207), (0x18, -4207), (0x1c, -8401), (0x20, -24802), (0x22, -15264), (0x24, -4207), (0x28, -4207), (0x2c, -8401), (0x30, -7858), (0x32, 239), (0x34, -8401), (0x38, -8401), (0x3c, -22757)]),
    (13517290800, PairScoredRow.ofMoment 0x454 [(0x0, 23095), (0x1, -4880), (0x2, -4880), (0x3, -20319), (0x4, 35397), (0x5, -7017), (0x8, 35397), (0x9, -7017), (0xc, -36036), (0xd, 5087), (0x10, 35397), (0x12, -7017), (0x14, 3202), (0x18, 3202), (0x1c, 538), (0x20, 35397), (0x22, -7017), (0x24, 3202), (0x28, 3202), (0x2c, 538), (0x30, -36036), (0x32, 5087), (0x34, 538), (0x38, 538), (0x3c, -33263)]),
    (247794732000000000000, PairScoredRow.ofCut 0x454 0x3 0x1115111511151300 0x0),
    (27027885600, PairScoredRow.ofMoment 0x454 [(0x1, 16506), (0x2, -16506), (0x4, 15912), (0x5, -24687), (0x8, 15912), (0x9, -24687), (0xc, 15813), (0xd, 40673), (0x10, -15912), (0x12, 24687), (0x1c, -23429), (0x20, -15912), (0x22, 24687), (0x2c, -23429), (0x30, -15813), (0x32, -40673), (0x34, 23429), (0x38, 23429)])
  ]

private theorem pairDataCorrect18 : semanticRows18.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData18 := by rfl

theorem coreGroup18 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group18.group.evaluate B (degreePrunedRootSource B 6 0x454) = Erdos23Certificate103R1H8Core.g18 B := by
  change (EvaluatedRootGroup.prunedPair 0x454 semanticRows18).evaluate B _ = _
  exact core_pairScore 0x454 semanticRows18 B _ _ pairDataCorrect18

theorem corePinnedGroup18 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g18 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x454) Erdos23Certificate103R1H8Core.pairData18 v := by
  rw [← coreGroup18 B]
  change (EvaluatedRootGroup.prunedPair 0x454 semanticRows18).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x454 semanticRows18 B _ pivot pairDataCorrect18

private def semanticRows19 : List (ℕ × PairScoredRow 25 6 103 103 0x455) := [
    (185277474000000000000, PairScoredRow.ofUpper 0x455),
    (421486272000000000000, PairScoredRow.ofIntegerProfileGap 0x455 (-10) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 1).toNat)),
    (903540402000000000000, PairScoredRow.ofCut 0x455 0x3 0x1115111111113110 0x0),
    (285264018000, PairScoredRow.ofMoment 0x455 [(0x0, 21400), (0x1, 23450), (0x2, 23450), (0x4, -758), (0x5, -18525), (0x8, -758), (0x9, -18525), (0xc, -15844), (0xd, 17113), (0x10, -758), (0x12, -18525), (0x14, 18412), (0x18, 18412), (0x1c, 5790), (0x20, -758), (0x22, -18525), (0x24, 18412), (0x28, 18412), (0x2c, 5790), (0x30, -15844), (0x32, 17113), (0x34, 5790), (0x38, 5790), (0x3c, -67002)]),
    (60969178800, PairScoredRow.ofMoment 0x455 [(0x1, -22229), (0x2, 22229), (0x4, -1082), (0x5, -10193), (0x8, -1082), (0x9, -10193), (0xc, -20727), (0xd, -44912), (0x10, 1082), (0x12, 10193), (0x1c, 30406), (0x20, 1082), (0x22, 10193), (0x2c, 30406), (0x30, 20727), (0x32, 44912), (0x34, -30406), (0x38, -30406)]),
    (1198172718000000000000, PairScoredRow.ofCut 0x455 0xd 0x115010501050005 0x0),
    (339733515600, PairScoredRow.ofMoment 0x455 [(0x1, 1558), (0x2, -1558), (0x4, -24954), (0x5, 12549), (0x8, -24954), (0x9, 12549), (0xc, 7919), (0xd, -50576), (0x10, 24954), (0x12, -12549), (0x1c, 20206), (0x20, 24954), (0x22, -12549), (0x2c, 20206), (0x30, -7919), (0x32, 50576), (0x34, -20206), (0x38, -20206)]),
    (62321709600, PairScoredRow.ofMoment 0x455 [(0x0, -22600), (0x1, 12908), (0x2, 12908), (0x4, -26391), (0x5, 21848), (0x8, -26391), (0x9, 21848), (0xc, -4909), (0xd, -18135), (0x10, -26391), (0x12, 21848), (0x14, -25578), (0x18, -25578), (0x1c, -11897), (0x20, -26391), (0x22, 21848), (0x24, -25578), (0x28, -25578), (0x2c, -11897), (0x30, -4909), (0x32, -18135), (0x34, -11897), (0x38, -11897), (0x3c, 23911)]),
    (140059288800, PairScoredRow.ofMoment 0x455 [(0x4, 20459), (0x5, 18498), (0x8, -20459), (0x9, -18498), (0x10, -1537), (0x12, -1389), (0x14, 41979), (0x18, -48798), (0x1c, 716), (0x20, 1537), (0x22, 1389), (0x24, 48798), (0x28, -41979), (0x2c, -716), (0x34, -9535), (0x38, 9535)]),
    (107263537200, PairScoredRow.ofMoment 0x455 [(0x0, 31985), (0x1, 33176), (0x2, 33176), (0x4, -5765), (0x5, -23900), (0x8, -5765), (0x9, -23900), (0xc, 20709), (0xd, -1463), (0x10, -5765), (0x12, -23900), (0x14, 11023), (0x18, 11023), (0x1c, 8018), (0x20, -5765), (0x22, -23900), (0x24, 11023), (0x28, 11023), (0x2c, 8018), (0x30, 20709), (0x32, -1463), (0x34, 8018), (0x38, 8018), (0x3c, -52466)]),
    (11752632000, PairScoredRow.ofMoment 0x455 [(0x0, -31719), (0x1, -677), (0x2, -677), (0x4, -25037), (0x5, 18250), (0x8, -25037), (0x9, 18250), (0xc, 12171), (0xd, 36169), (0x10, -25037), (0x12, 18250), (0x14, -9389), (0x18, -9389), (0x1c, -1076), (0x20, -25037), (0x22, 18250), (0x24, -9389), (0x28, -9389), (0x2c, -1076), (0x30, 12171), (0x32, 36169), (0x34, -1076), (0x38, -1076), (0x3c, -43398)]),
    (741671737200, PairScoredRow.ofMoment 0x455 [(0x4, 8150), (0x5, 11110), (0x8, -8150), (0x9, -11110), (0x10, -10628), (0x12, -14488), (0x14, -8630), (0x18, -65395), (0x1c, 9262), (0x20, 10628), (0x22, 14488), (0x24, 65395), (0x28, 8630), (0x2c, -9262), (0x34, -7103), (0x38, 7103)])
  ]

private theorem pairDataCorrect19 : semanticRows19.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData19 := by rfl

theorem coreGroup19 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group19.group.evaluate B (degreePrunedRootSource B 6 0x455) = Erdos23Certificate103R1H8Core.g19 B := by
  change (EvaluatedRootGroup.prunedPair 0x455 semanticRows19).evaluate B _ = _
  exact core_pairScore 0x455 semanticRows19 B _ _ pairDataCorrect19

theorem corePinnedGroup19 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g19 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x455) Erdos23Certificate103R1H8Core.pairData19 v := by
  rw [← coreGroup19 B]
  change (EvaluatedRootGroup.prunedPair 0x455 semanticRows19).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x455 semanticRows19 B _ pivot pairDataCorrect19

private def semanticRows20 : List (ℕ × PairScoredRow 25 6 103 103 0x45e) := [
    (430115616000000000000, PairScoredRow.ofUpper 0x45e),
    (56428632000000000000, PairScoredRow.ofIntegerProfileGap 0x45e (-7) (fun p => (p.testBit 4).toNat)),
    (253586844000, PairScoredRow.ofMoment 0x45e [(0x4, -33101), (0x8, 33101), (0x14, -43679), (0x18, 43679), (0x24, -43679), (0x28, 43679), (0x34, -9413), (0x38, 9413)]),
    (63027504000, PairScoredRow.ofMoment 0x45e [(0x0, -4706), (0x1, -35723), (0x2, -5377), (0x3, -12936), (0x4, 19784), (0x8, 19784), (0xc, -19159), (0x10, -10173), (0x12, 26300), (0x14, -9313), (0x18, -9313), (0x1c, 8107), (0x20, -10173), (0x22, 26300), (0x24, -9313), (0x28, -9313), (0x2c, 8107), (0x30, -7809), (0x32, 254), (0x34, -11679), (0x38, -11679), (0x3c, 70378)]),
    (360031435200, PairScoredRow.ofMoment 0x45e [(0x0, 23526), (0x1, 2065), (0x2, -4393), (0x3, -4403), (0x4, -4488), (0x8, -4488), (0xc, -60312), (0x10, 24268), (0x12, -5283), (0x14, 106), (0x18, 106), (0x1c, 5661), (0x20, 24268), (0x22, -5283), (0x24, 106), (0x28, 106), (0x2c, 5661), (0x30, 25825), (0x32, 47811), (0x34, -26438), (0x38, -26438), (0x3c, -8784)])
  ]

private theorem pairDataCorrect20 : semanticRows20.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData20 := by rfl

theorem coreGroup20 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group20.group.evaluate B (degreePrunedRootSource B 6 0x45e) = Erdos23Certificate103R1H8Core.g20 B := by
  change (EvaluatedRootGroup.prunedPair 0x45e semanticRows20).evaluate B _ = _
  exact core_pairScore 0x45e semanticRows20 B _ _ pairDataCorrect20

theorem corePinnedGroup20 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g20 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x45e) Erdos23Certificate103R1H8Core.pairData20 v := by
  rw [← coreGroup20 B]
  change (EvaluatedRootGroup.prunedPair 0x45e semanticRows20).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x45e semanticRows20 B _ pivot pairDataCorrect20

private def semanticRows21 : List (ℕ × PairScoredRow 25 6 103 103 0x4a1) := [
    (802204092000000000000, PairScoredRow.ofLower 0x4a1),
    (6689768976000000000000, PairScoredRow.ofIntegerProfileGap 0x4a1 (-7) (fun p => (p.testBit 4).toNat)),
    (521737416000000000000, PairScoredRow.ofIntegerProfileGap 0x4a1 (-12) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 1).toNat)),
    (2870660448000000000000, PairScoredRow.ofIntegerProfileGap 0x4a1 (-13) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 5).toNat)),
    (1672952623200, PairScoredRow.ofMoment 0x4a1 [(0x5, 51731), (0x6, -4573), (0x9, -51731), (0xa, 4573), (0x15, -47803), (0x19, 47803), (0x26, 4226), (0x2a, -4226)]),
    (647832607200, PairScoredRow.ofMoment 0x4a1 [(0x0, -56258), (0x1, 27955), (0x2, 27955), (0x4, -15683), (0x5, 3406), (0x6, 3406), (0x8, -15683), (0x9, 3406), (0xa, 3406), (0x10, 29682), (0x11, -7523), (0x14, -7479), (0x15, 10675), (0x18, -7479), (0x19, 10675), (0x20, 29682), (0x22, -7523), (0x24, -7479), (0x26, 10675), (0x28, -7479), (0x2a, 10675), (0x30, 38905), (0x34, -18239), (0x38, -18239)]),
    (422817688800, PairScoredRow.ofMoment 0x4a1 [(0x1, -13694), (0x2, 13694), (0x5, -14576), (0x6, 14576), (0x9, -14576), (0xa, 14576), (0x10, -12713), (0x11, -13401), (0x14, -26833), (0x15, -36099), (0x18, -26833), (0x19, -36099), (0x20, 12713), (0x22, 13401), (0x24, 26833), (0x26, 36099), (0x28, 26833), (0x2a, 36099)]),
    (1162856088000000000000, PairScoredRow.ofCut 0x4a1 0x35 0x40501000747 0x0),
    (219514478400, PairScoredRow.ofMoment 0x4a1 [(0x1, -44157), (0x2, 44157), (0x5, -30033), (0x6, 30033), (0x9, -30033), (0xa, 30033), (0x10, 10806), (0x11, -4047), (0x14, 17413), (0x15, -15915), (0x18, 17413), (0x19, -15915), (0x20, -10806), (0x22, 4047), (0x24, -17413), (0x26, 15915), (0x28, -17413), (0x2a, 15915)]),
    (178401592800, PairScoredRow.ofMoment 0x4a1 [(0x1, -54036), (0x2, 54036), (0x5, 8370), (0x6, -8370), (0x9, 8370), (0xa, -8370), (0x10, 25982), (0x11, 29205), (0x14, -12148), (0x15, 7641), (0x18, -12148), (0x19, 7641), (0x20, -25982), (0x22, -29205), (0x24, 12148), (0x26, -7641), (0x28, 12148), (0x2a, -7641)]),
    (302468918400, PairScoredRow.ofMoment 0x4a1 [(0x0, 45215), (0x1, 7500), (0x2, 7500), (0x4, 32388), (0x5, 3474), (0x6, 3474), (0x8, 32388), (0x9, 3474), (0xa, 3474), (0x10, -9069), (0x11, 14392), (0x14, 19294), (0x15, -17786), (0x18, 19294), (0x19, -17786), (0x20, -9069), (0x22, 14392), (0x24, 19294), (0x26, -17786), (0x28, 19294), (0x2a, -17786), (0x30, -48614), (0x34, -461), (0x38, -461)]),
    (703053921600, PairScoredRow.ofMoment 0x4a1 [(0x4, 11560), (0x5, 42709), (0x6, 42709), (0x8, -11560), (0x9, -42709), (0xa, -42709), (0x14, 24469), (0x15, -3052), (0x18, -24469), (0x19, 3052), (0x24, 24469), (0x26, -3052), (0x28, -24469), (0x2a, 3052), (0x34, 1433), (0x38, -1433)]),
    (1875836142000000000000, PairScoredRow.ofCut 0x4a1 0x26 0x100000003330722 0x0),
    (1142336736000, PairScoredRow.ofMoment 0x4a1 [(0x1, -11650), (0x2, 11650), (0x5, -19421), (0x6, 19421), (0x9, -19421), (0xa, 19421), (0x10, 30798), (0x11, -15391), (0x14, 36661), (0x15, 10874), (0x18, 36661), (0x19, 10874), (0x20, -30798), (0x22, 15391), (0x24, -36661), (0x26, -10874), (0x28, -36661), (0x2a, -10874)]),
    (247808901600, PairScoredRow.ofMoment 0x4a1 [(0x5, 30399), (0x6, -30399), (0x9, -30399), (0xa, 30399), (0x14, -2443), (0x15, -39622), (0x18, 2443), (0x19, 39622), (0x24, 2443), (0x26, 39622), (0x28, -2443), (0x2a, -39622)]),
    (492521212800, PairScoredRow.ofMoment 0x4a1 [(0x0, 10073), (0x1, 18190), (0x2, 18190), (0x4, 24705), (0x5, -12179), (0x6, -12179), (0x8, 24705), (0x9, -12179), (0xa, -12179), (0x10, 20750), (0x11, -32027), (0x14, 20976), (0x15, -8740), (0x18, 20976), (0x19, -8740), (0x20, 20750), (0x22, -32027), (0x24, 20976), (0x26, -8740), (0x28, 20976), (0x2a, -8740), (0x30, 48973), (0x34, -4810), (0x38, -4810)]),
    (217213149600, PairScoredRow.ofMoment 0x4a1 [(0x0, 6596), (0x1, 36666), (0x2, 36666), (0x4, 27333), (0x5, 603), (0x6, 603), (0x8, 27333), (0x9, 603), (0xa, 603), (0x10, 38168), (0x11, -18733), (0x14, -9509), (0x15, -13259), (0x18, -9509), (0x19, -13259), (0x20, 38168), (0x22, -18733), (0x24, -9509), (0x26, -13259), (0x28, -9509), (0x2a, -13259), (0x30, 21888), (0x34, -17502), (0x38, -17502)]),
    (686475043200, PairScoredRow.ofMoment 0x4a1 [(0x4, 41504), (0x5, -12637), (0x6, -12637), (0x8, -41504), (0x9, 12637), (0xa, 12637), (0x14, 3400), (0x15, 36910), (0x18, -3400), (0x19, -36910), (0x24, 3400), (0x26, 36910), (0x28, -3400), (0x2a, -36910), (0x34, 14502), (0x38, -14502)]),
    (788740164000, PairScoredRow.ofMoment 0x4a1 [(0x5, 45620), (0x6, -45620), (0x9, -45620), (0xa, 45620), (0x14, 2339), (0x15, -20331), (0x18, -2339), (0x19, 20331), (0x24, -2339), (0x26, 20331), (0x28, 2339), (0x2a, -20331)]),
    (817073251200, PairScoredRow.ofMoment 0x4a1 [(0x4, 4742), (0x5, -20048), (0x6, -20048), (0x8, -4742), (0x9, 20048), (0xa, 20048), (0x14, 42376), (0x15, 9946), (0x18, -42376), (0x19, -9946), (0x24, 42376), (0x26, 9946), (0x28, -42376), (0x2a, -9946), (0x34, 19604), (0x38, -19604)]),
    (159404940000, PairScoredRow.ofMoment 0x4a1 [(0x0, -13872), (0x1, 10964), (0x2, 10964), (0x4, -28130), (0x5, -326), (0x6, -326), (0x8, -28130), (0x9, -326), (0xa, -326), (0x10, 6488), (0x11, -49401), (0x14, -22777), (0x15, 10636), (0x18, -22777), (0x19, 10636), (0x20, 6488), (0x22, -49401), (0x24, -22777), (0x26, 10636), (0x28, -22777), (0x2a, 10636), (0x30, 21856), (0x34, -2604), (0x38, -2604)]),
    (547370870400, PairScoredRow.ofMoment 0x4a1 [(0x0, 47437), (0x1, -9232), (0x2, -9232), (0x4, 46350), (0x5, 808), (0x6, 808), (0x8, 46350), (0x9, 808), (0xa, 808), (0x10, 9863), (0x11, 19139), (0x14, -12030), (0x15, -14647), (0x18, -12030), (0x19, -14647), (0x20, 9863), (0x22, 19139), (0x24, -12030), (0x26, -14647), (0x28, -12030), (0x2a, -14647), (0x30, -30174), (0x34, 1654), (0x38, 1654)]),
    (1083560364000, PairScoredRow.ofMoment 0x4a1 [(0x5, 29312), (0x6, -29312), (0x9, -29312), (0xa, 29312), (0x14, 28613), (0x15, -28672), (0x18, -28613), (0x19, 28672), (0x24, -28613), (0x26, 28672), (0x28, 28613), (0x2a, -28672)]),
    (69961478400, PairScoredRow.ofMoment 0x4a1 [(0x1, 54851), (0x2, -54851), (0x5, 792), (0x6, -792), (0x9, 792), (0xa, -792), (0x10, -17531), (0x11, -25518), (0x14, 18836), (0x15, 12688), (0x18, 18836), (0x19, 12688), (0x20, 17531), (0x22, 25518), (0x24, -18836), (0x26, -12688), (0x28, -18836), (0x2a, -12688)])
  ]

private theorem pairDataCorrect21 : semanticRows21.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData21 := by rfl

theorem coreGroup21 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group21.group.evaluate B (degreePrunedRootSource B 6 0x4a1) = Erdos23Certificate103R1H8Core.g21 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a1 semanticRows21).evaluate B _ = _
  exact core_pairScore 0x4a1 semanticRows21 B _ _ pairDataCorrect21

theorem corePinnedGroup21 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g21 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4a1) Erdos23Certificate103R1H8Core.pairData21 v := by
  rw [← coreGroup21 B]
  change (EvaluatedRootGroup.prunedPair 0x4a1 semanticRows21).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4a1 semanticRows21 B _ pivot pairDataCorrect21

private def semanticRows22 : List (ℕ × PairScoredRow 25 6 103 103 0x4a3) := [
    (2417463936000000000000, PairScoredRow.ofUpper 0x4a3),
    (1270229040000000000000, PairScoredRow.ofIntegerProfileGap 0x4a3 (-5) (fun p => (p.testBit 0).toNat)),
    (454548096000000000000, PairScoredRow.ofIntegerProfileGap 0x4a3 (-6) (fun p => (p.testBit 1).toNat)),
    (2611624176000000000000, PairScoredRow.ofIntegerProfileGap 0x4a3 (-7) (fun p => (p.testBit 5).toNat)),
    (1359771480000000000000, PairScoredRow.ofCut 0x4a3 0x15 0x101054501000705 0x0),
    (288797112000000000000, PairScoredRow.ofCut 0x4a3 0x26 0x100000003130703 0x0),
    (382250059200, PairScoredRow.ofMoment 0x4a3 [(0x2, 18298), (0x4, -18298), (0x8, 32067), (0x9, 14025), (0xa, -16132), (0x10, -32067), (0x11, -14025), (0x14, 16132), (0x22, -44769), (0x24, 44769), (0x28, -32425), (0x2a, 11147), (0x30, 32425), (0x34, -11147)]),
    (2167134984000000000000, PairScoredRow.ofCut 0x4a3 0x1 0x111055403110540 0x0),
    (954031219200, PairScoredRow.ofMoment 0x4a3 [(0x0, -563), (0x1, 828), (0x2, 9024), (0x4, 9024), (0x6, 35309), (0x8, -17140), (0x9, -5337), (0xa, -18146), (0x10, -17140), (0x11, -5337), (0x14, -18146), (0x18, -30146), (0x19, -30584), (0x20, 14715), (0x22, 41974), (0x24, 41974), (0x26, 11234), (0x28, -14047), (0x2a, 15818), (0x30, -14047), (0x34, 15818), (0x38, -26090)]),
    (554409360000000000000, PairScoredRow.ofCut 0x4a3 0x34 0x40003000746 0x0),
    (155659852800, PairScoredRow.ofMoment 0x4a3 [(0x0, 55183), (0x1, 19978), (0x2, 23711), (0x4, 23711), (0x6, 30553), (0x8, 3285), (0x9, -22664), (0xa, -2251), (0x10, 3285), (0x11, -22664), (0x14, -2251), (0x18, 22379), (0x19, 4823), (0x20, -16482), (0x22, -6934), (0x24, -6934), (0x26, -3726), (0x28, 9854), (0x2a, -21220), (0x30, 9854), (0x34, -21220), (0x38, -37923)]),
    (1296408686400, PairScoredRow.ofMoment 0x4a3 [(0x0, 757), (0x1, -13908), (0x2, -18552), (0x4, -18552), (0x6, -6563), (0x8, 2116), (0x9, -45556), (0xa, 24294), (0x10, 2116), (0x11, -45556), (0x14, 24294), (0x18, 2707), (0x19, 4495), (0x20, 19791), (0x22, -7402), (0x24, -7402), (0x26, 44403), (0x28, 19762), (0x2a, 1246), (0x30, 19762), (0x34, 1246), (0x38, 21212)]),
    (1184927860800, PairScoredRow.ofMoment 0x4a3 [(0x0, -50877), (0x1, -35299), (0x2, 7098), (0x4, 7098), (0x6, 23157), (0x8, 21977), (0x9, -2382), (0xa, 15914), (0x10, 21977), (0x11, -2382), (0x14, 15914), (0x18, -13743), (0x19, 7285), (0x20, 19347), (0x22, -10608), (0x24, -10608), (0x26, -4447), (0x28, -29097), (0x2a, 24367), (0x30, -29097), (0x34, 24367), (0x38, -17401)]),
    (683173713600, PairScoredRow.ofMoment 0x4a3 [(0x2, -37660), (0x4, 37660), (0x8, -22264), (0x9, -27347), (0xa, -23037), (0x10, 22264), (0x11, 27347), (0x14, 23037), (0x22, 6520), (0x24, -6520), (0x28, 6741), (0x2a, -41467), (0x30, -6741), (0x34, 41467)]),
    (44206300800, PairScoredRow.ofMoment 0x4a3 [(0x0, 3227), (0x1, -34799), (0x2, 5011), (0x4, 5011), (0x6, 48264), (0x8, -21035), (0x9, -4233), (0xa, -21405), (0x10, -21035), (0x11, -4233), (0x14, -21405), (0x18, 12362), (0x19, -24056), (0x20, -5612), (0x22, 34155), (0x24, 34155), (0x26, 31006), (0x28, -6247), (0x2a, 10812), (0x30, -6247), (0x34, 10812), (0x38, 13873)])
  ]

private theorem pairDataCorrect22 : semanticRows22.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData22 := by rfl

theorem coreGroup22 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group22.group.evaluate B (degreePrunedRootSource B 6 0x4a3) = Erdos23Certificate103R1H8Core.g22 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a3 semanticRows22).evaluate B _ = _
  exact core_pairScore 0x4a3 semanticRows22 B _ _ pairDataCorrect22

theorem corePinnedGroup22 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g22 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4a3) Erdos23Certificate103R1H8Core.pairData22 v := by
  rw [← coreGroup22 B]
  change (EvaluatedRootGroup.prunedPair 0x4a3 semanticRows22).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4a3 semanticRows22 B _ pivot pairDataCorrect22

private def semanticRows23 : List (ℕ × PairScoredRow 25 6 103 103 0x49e) := [
    (78547824000000000000, PairScoredRow.ofUpper 0x49e),
    (9790106400, PairScoredRow.ofMoment 0x49e [(0x1, 37391), (0x2, -37391), (0x10, 20038), (0x11, 42055), (0x14, -13056), (0x18, -13056), (0x1c, 33028), (0x20, -20038), (0x22, -42055), (0x24, 13056), (0x28, 13056), (0x2c, -33028)]),
    (126748735200, PairScoredRow.ofMoment 0x49e [(0x4, -31828), (0x8, 31828), (0x14, -31610), (0x18, 31610), (0x24, -31610), (0x28, 31610), (0x34, -44593), (0x38, 44593)]),
    (271278252000, PairScoredRow.ofMoment 0x49e [(0x1, -32574), (0x2, 32574), (0x10, -10426), (0x11, -35440), (0x14, 16498), (0x18, 16498), (0x1c, -45053), (0x20, 10426), (0x22, 35440), (0x24, -16498), (0x28, -16498), (0x2c, 45053)])
  ]

private theorem pairDataCorrect23 : semanticRows23.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData23 := by rfl

theorem coreGroup23 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group23.group.evaluate B (degreePrunedRootSource B 6 0x49e) = Erdos23Certificate103R1H8Core.g23 B := by
  change (EvaluatedRootGroup.prunedPair 0x49e semanticRows23).evaluate B _ = _
  exact core_pairScore 0x49e semanticRows23 B _ _ pairDataCorrect23

theorem corePinnedGroup23 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g23 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x49e) Erdos23Certificate103R1H8Core.pairData23 v := by
  rw [← coreGroup23 B]
  change (EvaluatedRootGroup.prunedPair 0x49e semanticRows23).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x49e semanticRows23 B _ pivot pairDataCorrect23

private def semanticRows24 : List (ℕ × PairScoredRow 25 6 103 103 0xde) := [
    (9682020000000000000, PairScoredRow.ofLower 0xde),
    (31643094000000000000, PairScoredRow.ofCut 0xde 0x3c 0xf0000000f 0x0),
    (333635478000000000000, PairScoredRow.ofCut 0xde 0x3c 0x10001011f 0x0),
    (260647776000000000000, PairScoredRow.ofCut 0xde 0x23 0x1000000011111111 0x0),
    (54054772800, PairScoredRow.ofMoment 0xde [(0x0, 23008), (0x1, 19727), (0x2, 19727), (0x3, 43848), (0x4, -2803), (0x8, -2803), (0xc, -22331), (0x10, -2803), (0x14, -22331), (0x18, -22331), (0x1c, 27645), (0x20, -40752), (0x21, 11434), (0x22, 11434), (0x23, -10516), (0x24, 2736), (0x28, 2736), (0x2c, -15897), (0x30, 2736), (0x34, -15897), (0x38, -15897), (0x3c, -40896)]),
    (274763598000000000000, PairScoredRow.ofCut 0xde 0x3 0x1111111111111110 0x0),
    (143105690400, PairScoredRow.ofMoment 0xde [(0x0, 55943), (0x1, 3547), (0x2, 3547), (0x3, -27820), (0x4, 21145), (0x8, 21145), (0xc, -2694), (0x10, 21145), (0x14, -2694), (0x18, -2694), (0x1c, 13160), (0x20, 2392), (0x21, 3327), (0x22, 3327), (0x23, -20707), (0x24, 19965), (0x28, 19965), (0x2c, -5604), (0x30, 19965), (0x34, -5604), (0x38, -5604), (0x3c, -52805)])
  ]

private theorem pairDataCorrect24 : semanticRows24.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData24 := by rfl

theorem coreGroup24 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group24.group.evaluate B (degreePrunedRootSource B 6 0xde) = Erdos23Certificate103R1H8Core.g24 B := by
  change (EvaluatedRootGroup.prunedPair 0xde semanticRows24).evaluate B _ = _
  exact core_pairScore 0xde semanticRows24 B _ _ pairDataCorrect24

theorem corePinnedGroup24 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g24 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xde) Erdos23Certificate103R1H8Core.pairData24 v := by
  rw [← coreGroup24 B]
  change (EvaluatedRootGroup.prunedPair 0xde semanticRows24).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xde semanticRows24 B _ pivot pairDataCorrect24

private def semanticRows25 : List (ℕ × PairScoredRow 25 6 103 103 0x4de) := [
    (697997832000000000000, PairScoredRow.ofUpper 0x4de),
    (210327264000000000000, PairScoredRow.ofIntegerProfileGap 0x4de (-11) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 5).toNat))
  ]

private theorem pairDataCorrect25 : semanticRows25.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData25 := by rfl

theorem coreGroup25 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group25.group.evaluate B (degreePrunedRootSource B 6 0x4de) = Erdos23Certificate103R1H8Core.g25 B := by
  change (EvaluatedRootGroup.prunedPair 0x4de semanticRows25).evaluate B _ = _
  exact core_pairScore 0x4de semanticRows25 B _ _ pairDataCorrect25

theorem corePinnedGroup25 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g25 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4de) Erdos23Certificate103R1H8Core.pairData25 v := by
  rw [← coreGroup25 B]
  change (EvaluatedRootGroup.prunedPair 0x4de semanticRows25).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4de semanticRows25 B _ pivot pairDataCorrect25

private def semanticRows26 : List (ℕ × PairScoredRow 25 6 103 103 0x4ac) := [
    (2828657376000000000000, PairScoredRow.ofUpper 0x4ac),
    (1592269920000000000000, PairScoredRow.ofIntegerProfileGap 0x4ac (-6) (fun p => (p.testBit 2).toNat)),
    (2008349856000000000000, PairScoredRow.ofIntegerProfileGap 0x4ac (-12) (fun p => ((p.testBit 2).toNat : ℤ) + (p.testBit 3).toNat)),
    (1170887616000000000000, PairScoredRow.ofIntegerProfileGap 0x4ac (-2) (fun p => (p.testBit 2 && p.testBit 5).toNat)),
    (1791719532000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x110051101310110 0x0),
    (54335030400, PairScoredRow.ofMoment 0x4ac [(0x0, -47901), (0x1, -28206), (0x2, -28206), (0x3, -13744), (0x4, 28931), (0x5, 12536), (0x8, 28931), (0xa, 12536), (0x10, -6098), (0x11, -11249), (0x14, 23722), (0x15, 17805), (0x18, -21175), (0x20, -6098), (0x22, -11249), (0x24, -21175), (0x28, 23722), (0x2a, 17805), (0x30, 21384), (0x34, 15751), (0x38, 15751)]),
    (376948209600, PairScoredRow.ofMoment 0x4ac [(0x0, -47361), (0x1, -27545), (0x2, -27545), (0x3, -8755), (0x4, -9030), (0x5, 13260), (0x8, -9030), (0xa, 13260), (0x10, -6150), (0x11, -11334), (0x14, -34390), (0x15, 17290), (0x18, -2128), (0x20, -6150), (0x22, -11334), (0x24, -2128), (0x28, -34390), (0x2a, 17290), (0x30, 14382), (0x34, 32683), (0x38, 32683)]),
    (948088958400, PairScoredRow.ofMoment 0x4ac [(0x1, 13734), (0x2, -13734), (0x4, 7756), (0x5, -20180), (0x8, -7756), (0xa, 20180), (0x10, 4474), (0x11, -35285), (0x14, -2930), (0x15, 23529), (0x18, -11389), (0x20, -4474), (0x22, 35285), (0x24, 11389), (0x28, 2930), (0x2a, -23529), (0x34, -48857), (0x38, 48857)]),
    (515222640000, PairScoredRow.ofMoment 0x4ac [(0x0, 41136), (0x1, 2878), (0x2, 2878), (0x3, 3954), (0x4, -234), (0x5, -28785), (0x8, -234), (0xa, -28785), (0x10, -5939), (0x11, 25717), (0x14, 33322), (0x15, -24169), (0x18, 7446), (0x20, -5939), (0x22, 25717), (0x24, 7446), (0x28, 33322), (0x2a, -24169), (0x30, -39494), (0x34, -9096), (0x38, -9096)]),
    (1202124456000, PairScoredRow.ofMoment 0x4ac [(0x1, -10508), (0x2, 10508), (0x4, 20599), (0x5, 7348), (0x8, -20599), (0xa, -7348), (0x10, -12922), (0x11, 10464), (0x14, -8808), (0x15, -34437), (0x18, 9561), (0x20, 12922), (0x22, -10464), (0x24, -9561), (0x28, 8808), (0x2a, 34437), (0x34, 52724), (0x38, -52724)]),
    (271268308800, PairScoredRow.ofMoment 0x4ac [(0x1, -49318), (0x2, 49318), (0x4, -2967), (0x5, 7600), (0x8, 2967), (0xa, -7600), (0x10, 16032), (0x11, 20529), (0x14, 26149), (0x15, 7550), (0x18, 22140), (0x20, -16032), (0x22, -20529), (0x24, -22140), (0x28, -26149), (0x2a, -7550), (0x34, 24326), (0x38, -24326)]),
    (932383972800, PairScoredRow.ofMoment 0x4ac [(0x0, -43294), (0x1, -10867), (0x2, -10867), (0x3, -17408), (0x4, 17168), (0x5, 24452), (0x8, 17168), (0xa, 24452), (0x10, -20180), (0x11, -31751), (0x14, -28739), (0x15, 16571), (0x18, 5002), (0x20, -20180), (0x22, -31751), (0x24, 5002), (0x28, -28739), (0x2a, 16571), (0x30, 9793), (0x34, 17654), (0x38, 17654)]),
    (1811386094400, PairScoredRow.ofMoment 0x4ac [(0x1, -21988), (0x2, 21988), (0x4, -37184), (0x5, 18225), (0x8, 37184), (0xa, -18225), (0x10, 12115), (0x11, 7697), (0x14, -27445), (0x15, -25538), (0x18, 18941), (0x20, -12115), (0x22, -7697), (0x24, -18941), (0x28, 27445), (0x2a, 25538), (0x34, 28837), (0x38, -28837)]),
    (58196088000000000000, PairScoredRow.ofCut 0x4ac 0x3c 0x50003042f 0x0),
    (863903678400, PairScoredRow.ofMoment 0x4ac [(0x1, 15533), (0x2, -15533), (0x4, -43812), (0x5, -21312), (0x8, 43812), (0xa, 21312), (0x10, -9898), (0x11, 41276), (0x14, -1243), (0x15, 5957), (0x18, -23020), (0x20, 9898), (0x22, -41276), (0x24, 23020), (0x28, 1243), (0x2a, -5957), (0x34, -4058), (0x38, 4058)]),
    (176623128000, PairScoredRow.ofMoment 0x4ac [(0x1, -28522), (0x2, 28522), (0x4, -8848), (0x5, 12520), (0x8, 8848), (0xa, -12520), (0x10, -22187), (0x11, 7486), (0x14, -38649), (0x15, -24182), (0x18, -1616), (0x20, 22187), (0x22, -7486), (0x24, 1616), (0x28, 38649), (0x2a, 24182), (0x34, 36359), (0x38, -36359)]),
    (2607582420000000000000, PairScoredRow.ofCut 0x4ac 0x34 0x4000102050f 0x0),
    (173779257600, PairScoredRow.ofMoment 0x4ac [(0x1, -13187), (0x2, 13187), (0x4, -10774), (0x5, -15103), (0x8, 10774), (0xa, 15103), (0x10, 8097), (0x11, -12617), (0x14, -14747), (0x15, -55353), (0x18, 901), (0x20, -8097), (0x22, 12617), (0x24, -901), (0x28, 14747), (0x2a, 55353), (0x34, 31224), (0x38, -31224)]),
    (6613704000, PairScoredRow.ofMoment 0x4ac [(0x0, -13087), (0x1, 7981), (0x2, 7981), (0x3, 8731), (0x4, -19542), (0x5, 17659), (0x8, -19542), (0xa, 17659), (0x10, 25146), (0x11, -16820), (0x14, -30640), (0x15, 22699), (0x18, 10539), (0x20, 25146), (0x22, -16820), (0x24, 10539), (0x28, -30640), (0x2a, 22699), (0x30, 47333), (0x34, -22765), (0x38, -22765)])
  ]

private theorem pairDataCorrect26 : semanticRows26.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData26 := by rfl

theorem coreGroup26 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group26.group.evaluate B (degreePrunedRootSource B 6 0x4ac) = Erdos23Certificate103R1H8Core.g26 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ac semanticRows26).evaluate B _ = _
  exact core_pairScore 0x4ac semanticRows26 B _ _ pairDataCorrect26

theorem corePinnedGroup26 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g26 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4ac) Erdos23Certificate103R1H8Core.pairData26 v := by
  rw [← coreGroup26 B]
  change (EvaluatedRootGroup.prunedPair 0x4ac semanticRows26).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4ac semanticRows26 B _ pivot pairDataCorrect26

private def semanticRows27 : List (ℕ × PairScoredRow 25 6 103 103 0xec) := [
    (870160176000000000000, PairScoredRow.ofUpper 0xec),
    (379093320000000000000, PairScoredRow.ofCut 0xec 0x3a 0x320010013b 0x0),
    (482026576320, PairScoredRow.ofMoment 0xec [(0x1, -66), (0x2, -43866), (0x3, -3990), (0x4, 43825), (0x5, 3974), (0x8, -27045), (0xa, -6440), (0x10, 27151), (0x14, 6446), (0x18, 10), (0x21, 61), (0x22, 40506), (0x23, -2387), (0x24, -40468), (0x25, 2378), (0x28, 24973), (0x2a, -3853), (0x30, -25072), (0x34, 3856), (0x38, 6)]),
    (1641893846400000000000, PairScoredRow.ofCut 0xec 0x27 0x101010001110501 0x0),
    (663075374400, PairScoredRow.ofMoment 0xec [(0x1, 12829), (0x2, -14591), (0x3, 6615), (0x4, -6167), (0x5, -25014), (0x8, 10779), (0xa, 14311), (0x10, -2851), (0x14, 33858), (0x18, -29770), (0x21, -14147), (0x22, 16089), (0x23, -9421), (0x24, 6801), (0x25, 35627), (0x28, -11887), (0x2a, -20383), (0x30, 3143), (0x34, -48224), (0x38, 42401)])
  ]

private theorem pairDataCorrect27 : semanticRows27.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData27 := by rfl

theorem coreGroup27 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group27.group.evaluate B (degreePrunedRootSource B 6 0xec) = Erdos23Certificate103R1H8Core.g27 B := by
  change (EvaluatedRootGroup.prunedPair 0xec semanticRows27).evaluate B _ = _
  exact core_pairScore 0xec semanticRows27 B _ _ pairDataCorrect27

theorem corePinnedGroup27 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g27 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xec) Erdos23Certificate103R1H8Core.pairData27 v := by
  rw [← coreGroup27 B]
  change (EvaluatedRootGroup.prunedPair 0xec semanticRows27).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xec semanticRows27 B _ pivot pairDataCorrect27

private def semanticRows28 : List (ℕ × PairScoredRow 25 6 103 103 0x4ec) := [
    (866105424000000000000, PairScoredRow.ofUpper 0x4ec),
    (3235796064000000000000, PairScoredRow.ofIntegerProfileGap 0x4ec (-6) (fun p => (p.testBit 3).toNat)),
    (1034377632000000000000, PairScoredRow.ofCut 0x4ec 0x27 0x101010001110503 0x0),
    (69417028800, PairScoredRow.ofMoment 0x4ec [(0x2, 11516), (0x3, 46345), (0x4, -11516), (0x5, -46345), (0x8, 23376), (0xa, 13428), (0x10, -23376), (0x14, -13428), (0x22, -43724), (0x24, 43724), (0x28, -8215), (0x2a, 3687), (0x30, 8215), (0x34, -3687)]),
    (228232699200, PairScoredRow.ofMoment 0x4ec [(0x0, -8417), (0x1, -22085), (0x2, -22399), (0x3, -24128), (0x4, -22399), (0x5, -24128), (0x8, -4167), (0xa, 22093), (0x10, -4167), (0x14, 22093), (0x18, -9175), (0x20, -2321), (0x22, 21943), (0x24, 21943), (0x28, 5852), (0x2a, -812), (0x30, 5852), (0x34, -812), (0x38, 71696)]),
    (1113116932800, PairScoredRow.ofMoment 0x4ec [(0x0, -46592), (0x1, -23943), (0x2, -18391), (0x3, -2579), (0x4, -18391), (0x5, -2579), (0x8, -12376), (0xa, -21765), (0x10, -12376), (0x14, -21765), (0x18, 19070), (0x20, -5317), (0x22, -11539), (0x24, -11539), (0x28, -137), (0x2a, 48170), (0x30, -137), (0x34, 48170), (0x38, -3653)])
  ]

private theorem pairDataCorrect28 : semanticRows28.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData28 := by rfl

theorem coreGroup28 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group28.group.evaluate B (degreePrunedRootSource B 6 0x4ec) = Erdos23Certificate103R1H8Core.g28 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ec semanticRows28).evaluate B _ = _
  exact core_pairScore 0x4ec semanticRows28 B _ _ pairDataCorrect28

theorem corePinnedGroup28 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g28 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4ec) Erdos23Certificate103R1H8Core.pairData28 v := by
  rw [← coreGroup28 B]
  change (EvaluatedRootGroup.prunedPair 0x4ec semanticRows28).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4ec semanticRows28 B _ pivot pairDataCorrect28

private def semanticRows29 : List (ℕ × PairScoredRow 25 6 103 103 0x4ad) := [
    (251446608000000000000, PairScoredRow.ofLower 0x4ad),
    (5040472608000000000000, PairScoredRow.ofIntegerProfileGap 0x4ad (-6) (fun p => (p.testBit 2).toNat)),
    (3332226384000000000000, PairScoredRow.ofCut 0x4ad 0x15 0x100051500000504 0x0),
    (842023836000000000000, PairScoredRow.ofCut 0x4ad 0x3 0x111051101310110 0x0),
    (1009000785600, PairScoredRow.ofMoment 0x4ad [(0x1, 31892), (0x2, -31892), (0x4, 5219), (0x5, 20859), (0x8, -5219), (0xa, -20859), (0x10, 3974), (0x11, 23738), (0x14, 5115), (0x15, 50851), (0x18, -5038), (0x20, -3974), (0x22, -23738), (0x24, 5038), (0x28, -5115), (0x2a, -50851), (0x34, -17432), (0x38, 17432)]),
    (610108185600, PairScoredRow.ofMoment 0x4ad [(0x1, -20810), (0x2, 20810), (0x4, -21976), (0x5, -34579), (0x8, 21976), (0xa, 34579), (0x10, 1863), (0x11, -13706), (0x14, -14316), (0x15, -42887), (0x18, 22572), (0x20, -1863), (0x22, 13706), (0x24, -22572), (0x28, 14316), (0x2a, 42887), (0x34, -11971), (0x38, 11971)]),
    (911262672000, PairScoredRow.ofMoment 0x4ad [(0x1, -3075), (0x2, 3075), (0x4, -15303), (0x5, -39871), (0x8, 15303), (0xa, 39871), (0x10, -1651), (0x11, -23689), (0x14, -8501), (0x15, 14893), (0x18, -19133), (0x20, 1651), (0x22, 23689), (0x24, 19133), (0x28, 8501), (0x2a, -14893), (0x34, -44075), (0x38, 44075)]),
    (447244344000000000000, PairScoredRow.ofCut 0x4ad 0x19 0x10041500100035 0x0),
    (1176075676800, PairScoredRow.ofMoment 0x4ad [(0x0, 17304), (0x1, 43557), (0x2, 43557), (0x4, 5093), (0x5, 9922), (0x8, 5093), (0xa, 9922), (0x10, 13847), (0x11, 2662), (0x14, -9062), (0x15, -19584), (0x18, -9982), (0x20, 13847), (0x22, 2662), (0x24, -9982), (0x28, -9062), (0x2a, -19584), (0x30, 2367), (0x34, -45407), (0x38, -45407)]),
    (712450641600, PairScoredRow.ofMoment 0x4ad [(0x0, 40602), (0x1, 36362), (0x2, 36362), (0x4, 4290), (0x5, -12424), (0x8, 4290), (0xa, -12424), (0x10, 7388), (0x11, -18614), (0x14, -10747), (0x15, 6135), (0x18, 12684), (0x20, 7388), (0x22, -18614), (0x24, 12684), (0x28, -10747), (0x2a, 6135), (0x30, 5838), (0x34, -44143), (0x38, -44143)]),
    (76990939200, PairScoredRow.ofMoment 0x4ad [(0x1, 31096), (0x2, -31096), (0x4, 20786), (0x5, -3882), (0x8, -20786), (0xa, 3882), (0x10, 4738), (0x11, -19657), (0x14, -3704), (0x15, 40136), (0x18, -15693), (0x20, -4738), (0x22, 19657), (0x24, 15693), (0x28, 3704), (0x2a, -40136), (0x34, -36142), (0x38, 36142)])
  ]

private theorem pairDataCorrect29 : semanticRows29.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData29 := by rfl

theorem coreGroup29 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group29.group.evaluate B (degreePrunedRootSource B 6 0x4ad) = Erdos23Certificate103R1H8Core.g29 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ad semanticRows29).evaluate B _ = _
  exact core_pairScore 0x4ad semanticRows29 B _ _ pairDataCorrect29

theorem corePinnedGroup29 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g29 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4ad) Erdos23Certificate103R1H8Core.pairData29 v := by
  rw [← coreGroup29 B]
  change (EvaluatedRootGroup.prunedPair 0x4ad semanticRows29).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4ad semanticRows29 B _ pivot pairDataCorrect29

private def semanticRows30 : List (ℕ × PairScoredRow 25 6 103 103 0xce0) := [
    (618953994000000000000, PairScoredRow.ofUpper 0xce0),
    (657064764000000000000, PairScoredRow.ofIntegerProfileGap 0xce0 (-7) (fun p => (p.testBit 2).toNat)),
    (2422967742000000000000, PairScoredRow.ofIntegerProfileGap 0xce0 (-13) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 4).toNat)),
    (1179663165000000000000, PairScoredRow.ofCut 0xce0 0x34 0xf8f 0x0),
    (208108431000, PairScoredRow.ofMoment 0xce0 [(0x5, 10296), (0x6, 10296), (0x7, -47833), (0x9, -10296), (0xa, -10296), (0xb, 47833), (0x14, -10296), (0x18, 10296), (0x24, -10296), (0x28, 10296), (0x34, 47833), (0x38, -47833)]),
    (157625197200, PairScoredRow.ofMoment 0xce0 [(0x4, 14101), (0x5, 18240), (0x6, 18240), (0x7, -41656), (0x8, -14101), (0x9, -18240), (0xa, -18240), (0xb, 41656), (0x14, 18240), (0x18, -18240), (0x24, 18240), (0x28, -18240), (0x34, -41656), (0x38, 41656)]),
    (192064847400, PairScoredRow.ofMoment 0xce0 [(0x4, 13510), (0x5, -4633), (0x6, -4633), (0x7, 48640), (0x8, -13510), (0x9, 4633), (0xa, 4633), (0xb, -48640), (0x14, -4633), (0x18, 4633), (0x24, -4633), (0x28, 4633), (0x34, 48640), (0x38, -48640)]),
    (82148868000, PairScoredRow.ofMoment 0xce0 [(0x0, -57163), (0x1, -26463), (0x2, -26463), (0x3, 15513), (0x4, 24844), (0x5, -9871), (0x6, -9871), (0x7, 18947), (0x8, 24844), (0x9, -9871), (0xa, -9871), (0xb, 18947), (0x10, -26463), (0x14, -9871), (0x18, -9871), (0x20, -26463), (0x24, -9871), (0x28, -9871), (0x30, 15513), (0x34, 18947), (0x38, 18947)]),
    (179751484800, PairScoredRow.ofMoment 0xce0 [(0x0, 58585), (0x1, 19572), (0x2, 19572), (0x3, -31206), (0x4, 10646), (0x5, 9798), (0x6, 9798), (0x7, -22876), (0x8, 10646), (0x9, 9798), (0xa, 9798), (0xb, -22876), (0x10, 19572), (0x14, 9798), (0x18, 9798), (0x20, 19572), (0x24, 9798), (0x28, 9798), (0x30, -31206), (0x34, -22876), (0x38, -22876)]),
    (14657788800, PairScoredRow.ofMoment 0xce0 [(0x5, -34055), (0x6, -34055), (0x7, -13435), (0x9, 34055), (0xa, 34055), (0xb, 13435), (0x14, -34055), (0x18, 34055), (0x24, -34055), (0x28, 34055), (0x34, -13435), (0x38, 13435)])
  ]

private theorem pairDataCorrect30 : semanticRows30.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData30 := by rfl

theorem coreGroup30 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group30.group.evaluate B (degreePrunedRootSource B 6 0xce0) = Erdos23Certificate103R1H8Core.g30 B := by
  change (EvaluatedRootGroup.prunedPair 0xce0 semanticRows30).evaluate B _ = _
  exact core_pairScore 0xce0 semanticRows30 B _ _ pairDataCorrect30

theorem corePinnedGroup30 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g30 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xce0) Erdos23Certificate103R1H8Core.pairData30 v := by
  rw [← coreGroup30 B]
  change (EvaluatedRootGroup.prunedPair 0xce0 semanticRows30).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xce0 semanticRows30 B _ pivot pairDataCorrect30

private def semanticRows31 : List (ℕ × PairScoredRow 25 6 103 103 0xce2) := [
    (2256339528000000000000, PairScoredRow.ofLower 0xce2),
    (1122230592000000000000, PairScoredRow.ofIntegerProfileGap 0xce2 (-6) (fun p => (p.testBit 1).toNat)),
    (1656938016000000000000, PairScoredRow.ofIntegerProfileGap 0xce2 (-11) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 2).toNat)),
    (42680116800, PairScoredRow.ofMoment 0xce2 [(0x0, -29136), (0x1, 8409), (0x2, -9956), (0x3, 5541), (0x4, -47288), (0x6, -21595), (0x8, -4327), (0x9, 21487), (0xa, -25488), (0xb, 43727), (0x10, -19916), (0x14, 5434), (0x18, -2068), (0x20, -19916), (0x24, 5434), (0x28, -2068), (0x30, 44564), (0x34, -10193), (0x38, 15975)]),
    (836448552000000000000, PairScoredRow.ofCut 0xce2 0x1 0x110011001100c44 0x0),
    (1543411411200, PairScoredRow.ofMoment 0xce2 [(0x10, -41795), (0x14, -35442), (0x18, -44688), (0x20, 41795), (0x24, 35442), (0x28, 44688)]),
    (372578169600, PairScoredRow.ofMoment 0xce2 [(0x0, 20953), (0x1, -19416), (0x2, 23545), (0x3, -6244), (0x4, 6598), (0x6, 18419), (0x8, 13937), (0x9, -15388), (0xa, 41557), (0xb, 6265), (0x10, -4208), (0x14, -36547), (0x18, 33126), (0x20, -4208), (0x24, -36547), (0x28, 33126), (0x30, -21307), (0x34, 2990), (0x38, -25419)]),
    (513652406400, PairScoredRow.ofMoment 0xce2 [(0x0, 35887), (0x1, 3527), (0x2, -16474), (0x3, 9673), (0x4, 24339), (0x6, -22064), (0x8, -703), (0x9, 3828), (0xa, 4086), (0xb, -57247), (0x10, 23049), (0x14, 25454), (0x18, -11787), (0x20, 23049), (0x24, 25454), (0x28, -11787), (0x30, 11819), (0x34, -24575), (0x38, 23804)]),
    (145316736000, PairScoredRow.ofMoment 0xce2 [(0x0, -10786), (0x1, -6556), (0x2, 25684), (0x3, -61799), (0x4, -13978), (0x6, 3113), (0x8, 4620), (0x9, -13898), (0xa, -5660), (0xb, 24861), (0x10, -11237), (0x14, -8185), (0x18, 22838), (0x20, -11237), (0x24, -8185), (0x28, 22838), (0x30, -5479), (0x34, 50616), (0x38, -16447)]),
    (1247087520000, PairScoredRow.ofMoment 0xce2 [(0x0, 34172), (0x1, -3966), (0x2, 1797), (0x3, -7236), (0x4, 22663), (0x6, 4685), (0x8, 21773), (0x9, -38811), (0xa, -9278), (0xb, -53725), (0x10, 33851), (0x14, 12176), (0x18, -11441), (0x20, 33851), (0x24, 12176), (0x28, -11441), (0x30, 5822), (0x34, 19108), (0x38, -4846)]),
    (152144524800, PairScoredRow.ofMoment 0xce2 [(0x0, -11617), (0x1, -3393), (0x2, 6141), (0x3, 13287), (0x4, 13915), (0x6, 10600), (0x8, 12906), (0x9, 27330), (0xa, -3057), (0xb, 18212), (0x10, -22174), (0x14, 14196), (0x18, -14534), (0x20, -22174), (0x24, 14196), (0x28, -14534), (0x30, 27103), (0x34, -71318), (0x38, 21191)]),
    (794155478400, PairScoredRow.ofMoment 0xce2 [(0x0, -12980), (0x1, -15759), (0x2, 11213), (0x3, 8628), (0x4, -48943), (0x6, 5773), (0x8, 7827), (0x9, 1207), (0xa, 28222), (0xb, 27693), (0x10, -9623), (0x14, -14794), (0x18, -14639), (0x20, -9623), (0x24, -14794), (0x28, -14639), (0x30, -36200), (0x34, -35971), (0x38, 40893)])
  ]

private theorem pairDataCorrect31 : semanticRows31.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData31 := by rfl

theorem coreGroup31 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group31.group.evaluate B (degreePrunedRootSource B 6 0xce2) = Erdos23Certificate103R1H8Core.g31 B := by
  change (EvaluatedRootGroup.prunedPair 0xce2 semanticRows31).evaluate B _ = _
  exact core_pairScore 0xce2 semanticRows31 B _ _ pairDataCorrect31

theorem corePinnedGroup31 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g31 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xce2) Erdos23Certificate103R1H8Core.pairData31 v := by
  rw [← coreGroup31 B]
  change (EvaluatedRootGroup.prunedPair 0xce2 semanticRows31).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xce2 semanticRows31 B _ pivot pairDataCorrect31

private def semanticRows32 : List (ℕ × PairScoredRow 25 6 103 103 0xce6) := [
    (175835880000000000000, PairScoredRow.ofLower 0xce6),
    (2129914440000000000000, PairScoredRow.ofIntegerProfileGap 0xce6 (-11) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 4).toNat)),
    (2417613390000000000000, PairScoredRow.ofCut 0xce6 0xb 0x111001100110010 0x0),
    (678796063200, PairScoredRow.ofMoment 0xce6 [(0x1, 52945), (0x2, -52945), (0x9, 46871), (0xa, -46871)]),
    (279166428000, PairScoredRow.ofMoment 0xce6 [(0x0, 44648), (0x1, 3158), (0x2, 3158), (0x3, -41299), (0x4, 29207), (0x8, 30581), (0x9, 16464), (0xa, 16464), (0xb, 18088), (0x10, 3505), (0x14, -7094), (0x18, 28429), (0x20, 3505), (0x24, -7094), (0x28, 28429), (0x30, -7534), (0x34, -30407), (0x38, -30009)]),
    (92246846400, PairScoredRow.ofMoment 0xce6 [(0x0, 38462), (0x1, -3578), (0x2, -3578), (0x3, -30033), (0x4, 11701), (0x8, 46114), (0x9, -2168), (0xa, -2168), (0xb, -34755), (0x10, 34259), (0x14, -5859), (0x18, 17851), (0x20, 34259), (0x24, -5859), (0x28, 17851), (0x30, -12361), (0x34, -23412), (0x38, 18922)])
  ]

private theorem pairDataCorrect32 : semanticRows32.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData32 := by rfl

theorem coreGroup32 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group32.group.evaluate B (degreePrunedRootSource B 6 0xce6) = Erdos23Certificate103R1H8Core.g32 B := by
  change (EvaluatedRootGroup.prunedPair 0xce6 semanticRows32).evaluate B _ = _
  exact core_pairScore 0xce6 semanticRows32 B _ _ pairDataCorrect32

theorem corePinnedGroup32 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g32 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xce6) Erdos23Certificate103R1H8Core.pairData32 v := by
  rw [← coreGroup32 B]
  change (EvaluatedRootGroup.prunedPair 0xce6 semanticRows32).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xce6 semanticRows32 B _ pivot pairDataCorrect32

private def semanticRows33 : List (ℕ × PairScoredRow 25 6 103 103 0xcde) := [
    (18678501000000000000, PairScoredRow.ofUpper 0xcde),
    (144409386000000000000, PairScoredRow.ofIntegerProfileGap 0xcde (-10) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 2).toNat)),
    (23556298800, PairScoredRow.ofMoment 0xcde [(0x1, 70711), (0x2, -70711)])
  ]

private theorem pairDataCorrect33 : semanticRows33.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData33 := by rfl

theorem coreGroup33 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group33.group.evaluate B (degreePrunedRootSource B 6 0xcde) = Erdos23Certificate103R1H8Core.g33 B := by
  change (EvaluatedRootGroup.prunedPair 0xcde semanticRows33).evaluate B _ = _
  exact core_pairScore 0xcde semanticRows33 B _ _ pairDataCorrect33

theorem corePinnedGroup33 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g33 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xcde) Erdos23Certificate103R1H8Core.pairData33 v := by
  rw [← coreGroup33 B]
  change (EvaluatedRootGroup.prunedPair 0xcde semanticRows33).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xcde semanticRows33 B _ pivot pairDataCorrect33

private def semanticRows34 : List (ℕ × PairScoredRow 25 6 103 103 0xcec) := [
    (141253524000000000000, PairScoredRow.ofUpper 0xcec),
    (1933492896000000000000, PairScoredRow.ofIntegerProfileGap 0xcec (-6) (fun p => (p.testBit 4).toNat)),
    (522309240000000000000, PairScoredRow.ofIntegerProfileGap 0xcec (-11) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 4).toNat)),
    (3080409390000000000000, PairScoredRow.ofCut 0xcec 0x34 0x1000100050f 0x0),
    (199446854400, PairScoredRow.ofMoment 0xcec [(0x10, 48440), (0x14, 36425), (0x18, 36425), (0x20, -48440), (0x24, -36425), (0x28, -36425)]),
    (815756148000, PairScoredRow.ofMoment 0xcec [(0x1, 11124), (0x2, -11124), (0x4, 15290), (0x5, 21806), (0x8, -15290), (0xa, -21806), (0x14, -22425), (0x18, 22425), (0x24, -22425), (0x28, 22425), (0x34, 56225), (0x38, -56225)]),
    (498710440800, PairScoredRow.ofMoment 0xcec [(0x0, 40074), (0x1, 3629), (0x2, 3629), (0x3, -9334), (0x4, 38426), (0x5, 25015), (0x8, 38426), (0xa, 25015), (0x10, 5530), (0x14, -10736), (0x18, -10736), (0x20, 5530), (0x24, -10736), (0x28, -10736), (0x30, -30747), (0x34, -36115), (0x38, -36115)]),
    (21233678400, PairScoredRow.ofMoment 0xcec [(0x1, -11461), (0x2, 11461), (0x4, -21702), (0x5, -28321), (0x8, 21702), (0xa, 28321), (0x14, 24108), (0x18, -24108), (0x24, 24108), (0x28, -24108), (0x34, -49327), (0x38, 49327)])
  ]

private theorem pairDataCorrect34 : semanticRows34.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData34 := by rfl

theorem coreGroup34 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group34.group.evaluate B (degreePrunedRootSource B 6 0xcec) = Erdos23Certificate103R1H8Core.g34 B := by
  change (EvaluatedRootGroup.prunedPair 0xcec semanticRows34).evaluate B _ = _
  exact core_pairScore 0xcec semanticRows34 B _ _ pairDataCorrect34

theorem corePinnedGroup34 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g34 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xcec) Erdos23Certificate103R1H8Core.pairData34 v := by
  rw [← coreGroup34 B]
  change (EvaluatedRootGroup.prunedPair 0xcec semanticRows34).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xcec semanticRows34 B _ pivot pairDataCorrect34

private def semanticRows35 : List (ℕ × PairScoredRow 25 6 103 103 0xd70) := [
    (121850496000000000000, PairScoredRow.ofLower 0xd70),
    (227265384000000000000, PairScoredRow.ofCut 0xd70 0x2d 0x100000105004d 0x0),
    (263018457600, PairScoredRow.ofMoment 0xd70 [(0x1, 36335), (0x2, 36335), (0x3, -11570), (0x4, 36335), (0x5, -11570), (0x6, -11570), (0x7, 25255), (0x8, -36335), (0x10, -36335), (0x18, 11570), (0x20, -36335), (0x28, 11570), (0x30, 11570), (0x38, -25255)]),
    (118852195200, PairScoredRow.ofMoment 0xd70 [(0x0, -10439), (0x1, 7407), (0x2, 7407), (0x3, -36476), (0x4, 7407), (0x5, -36476), (0x6, -36476), (0x7, -8655), (0x8, 7407), (0x9, 21826), (0x10, 7407), (0x12, 21826), (0x18, -36476), (0x20, 7407), (0x24, 21826), (0x28, -36476), (0x30, -36476), (0x38, -8655)]),
    (849430459200, PairScoredRow.ofMoment 0xd70 [(0x1, -24298), (0x2, -24298), (0x3, -16330), (0x4, -24298), (0x5, -16330), (0x6, -16330), (0x7, -49283), (0x8, 24298), (0x10, 24298), (0x18, 16330), (0x20, 24298), (0x28, 16330), (0x30, 16330), (0x38, 49283)]),
    (4696809600, PairScoredRow.ofMoment 0xd70 [(0x0, 49347), (0x1, 34214), (0x2, 34214), (0x3, -242), (0x4, 34214), (0x5, -242), (0x6, -242), (0x7, 1929), (0x8, 34214), (0x9, -13336), (0x10, 34214), (0x12, -13336), (0x18, -242), (0x20, 34214), (0x24, -13336), (0x28, -242), (0x30, -242), (0x38, 1929)]),
    (121970781600, PairScoredRow.ofMoment 0xd70 [(0x1, 13493), (0x2, -21908), (0x3, 19541), (0x4, 8416), (0x5, -50872), (0x6, 31330), (0x8, 13493), (0x9, -12526), (0x10, -21908), (0x12, 20338), (0x18, 19541), (0x20, 8416), (0x24, -7813), (0x28, -50872), (0x30, 31330)]),
    (214264521600, PairScoredRow.ofMoment 0xd70 [(0x0, 44294), (0x1, 32902), (0x2, 32902), (0x3, -15892), (0x4, 32902), (0x5, -15892), (0x6, -15892), (0x7, 1524), (0x8, 32902), (0x9, -2770), (0x10, 32902), (0x12, -2770), (0x18, -15892), (0x20, 32902), (0x24, -2770), (0x28, -15892), (0x30, -15892), (0x38, 1524)])
  ]

private theorem pairDataCorrect35 : semanticRows35.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData35 := by rfl

theorem coreGroup35 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group35.group.evaluate B (degreePrunedRootSource B 6 0xd70) = Erdos23Certificate103R1H8Core.g35 B := by
  change (EvaluatedRootGroup.prunedPair 0xd70 semanticRows35).evaluate B _ = _
  exact core_pairScore 0xd70 semanticRows35 B _ _ pairDataCorrect35

theorem corePinnedGroup35 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g35 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xd70) Erdos23Certificate103R1H8Core.pairData35 v := by
  rw [← coreGroup35 B]
  change (EvaluatedRootGroup.prunedPair 0xd70 semanticRows35).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xd70 semanticRows35 B _ pivot pairDataCorrect35

private def semanticRows36 : List (ℕ × PairScoredRow 25 6 103 103 0xd78) := [
    (1231111080000000000000, PairScoredRow.ofLower 0xd78),
    (804835782000000000000, PairScoredRow.ofCut 0xd78 0x36 0x1000100012b 0x0),
    (675071035200, PairScoredRow.ofMoment 0xd78 [(0x2, 28415), (0x3, 27171), (0x4, -28415), (0x5, -27171), (0x10, 28415), (0x12, 43688), (0x18, 27171), (0x20, -28415), (0x24, -43688), (0x28, -27171)]),
    (756203004000, PairScoredRow.ofMoment 0xd78 [(0x1, -21209), (0x2, -23413), (0x3, -14199), (0x4, -23413), (0x5, -14199), (0x6, -15334), (0x7, -53061), (0x8, 21209), (0x10, 23413), (0x18, 14199), (0x20, 23413), (0x28, 14199), (0x30, 15334), (0x38, 53061)]),
    (65523873600, PairScoredRow.ofMoment 0xd78 [(0x0, -27471), (0x1, 16019), (0x2, -4706), (0x3, -12280), (0x4, -4706), (0x5, -12280), (0x6, -57617), (0x7, 26167), (0x8, 16019), (0x10, -4706), (0x12, 3973), (0x18, -12280), (0x20, -4706), (0x24, 3973), (0x28, -12280), (0x30, -57617), (0x38, 26167)]),
    (103024512000, PairScoredRow.ofMoment 0xd78 [(0x0, 61108), (0x1, 21437), (0x2, 20396), (0x3, -9570), (0x4, 20396), (0x5, -9570), (0x6, 14003), (0x7, -38229), (0x8, 21437), (0x10, 20396), (0x12, -824), (0x18, -9570), (0x20, 20396), (0x24, -824), (0x28, -9570), (0x30, 14003), (0x38, -38229)]),
    (526750279200, PairScoredRow.ofMoment 0xd78 [(0x1, -22527), (0x2, 12577), (0x3, -34145), (0x4, 12577), (0x5, -34145), (0x6, -15767), (0x7, -39947), (0x8, 22527), (0x10, -12577), (0x18, 34145), (0x20, -12577), (0x28, 34145), (0x30, 15767), (0x38, 39947)]),
    (100165788000, PairScoredRow.ofMoment 0xd78 [(0x1, 8678), (0x2, -24471), (0x3, -19607), (0x4, -24471), (0x5, -19607), (0x6, -44388), (0x7, -31430), (0x8, -8678), (0x10, 24471), (0x18, 19607), (0x20, 24471), (0x28, 19607), (0x30, 44388), (0x38, 31430)]),
    (339638364000, PairScoredRow.ofMoment 0xd78 [(0x0, -16255), (0x1, -21400), (0x2, -25977), (0x3, 29709), (0x4, -25977), (0x5, 29709), (0x6, 33912), (0x7, -2344), (0x8, -21400), (0x10, -25977), (0x12, -11811), (0x18, 29709), (0x20, -25977), (0x24, -11811), (0x28, 29709), (0x30, 33912), (0x38, -2344)])
  ]

private theorem pairDataCorrect36 : semanticRows36.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData36 := by rfl

theorem coreGroup36 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group36.group.evaluate B (degreePrunedRootSource B 6 0xd78) = Erdos23Certificate103R1H8Core.g36 B := by
  change (EvaluatedRootGroup.prunedPair 0xd78 semanticRows36).evaluate B _ = _
  exact core_pairScore 0xd78 semanticRows36 B _ _ pairDataCorrect36

theorem corePinnedGroup36 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g36 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xd78) Erdos23Certificate103R1H8Core.pairData36 v := by
  rw [← coreGroup36 B]
  change (EvaluatedRootGroup.prunedPair 0xd78 semanticRows36).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xd78 semanticRows36 B _ pivot pairDataCorrect36

private def semanticRows37 : List (ℕ × PairScoredRow 25 6 103 103 0xdf8) := [
    (973179468000000000000, PairScoredRow.ofLower 0xdf8),
    (2602890864000000000000, PairScoredRow.ofIntegerProfileGap 0xdf8 (-5) (fun p => (p.testBit 0).toNat)),
    (999418392000000000000, PairScoredRow.ofIntegerProfileGap 0xdf8 (-10) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 3).toNat)),
    (48415669200, PairScoredRow.ofMoment 0xdf8 [(0x0, -50276), (0x1, -8564), (0x2, -8564), (0x3, -14626), (0x4, 1977), (0x5, -9500), (0x6, -9500), (0x7, 56429), (0x8, -8564), (0x10, -8564), (0x18, -14626), (0x20, 1977), (0x24, 3697), (0x28, -9500), (0x30, -9500), (0x38, 56429)]),
    (65901499200, PairScoredRow.ofMoment 0xdf8 [(0x0, -16219), (0x1, -17618), (0x2, -17618), (0x3, 30669), (0x4, -42760), (0x5, 21885), (0x6, 21885), (0x7, 5272), (0x8, -17618), (0x10, -17618), (0x18, 30669), (0x20, -42760), (0x24, -31400), (0x28, 21885), (0x30, 21885), (0x38, 5272)])
  ]

private theorem pairDataCorrect37 : semanticRows37.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData37 := by rfl

theorem coreGroup37 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group37.group.evaluate B (degreePrunedRootSource B 6 0xdf8) = Erdos23Certificate103R1H8Core.g37 B := by
  change (EvaluatedRootGroup.prunedPair 0xdf8 semanticRows37).evaluate B _ = _
  exact core_pairScore 0xdf8 semanticRows37 B _ _ pairDataCorrect37

theorem corePinnedGroup37 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g37 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xdf8) Erdos23Certificate103R1H8Core.pairData37 v := by
  rw [← coreGroup37 B]
  change (EvaluatedRootGroup.prunedPair 0xdf8 semanticRows37).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xdf8 semanticRows37 B _ pivot pairDataCorrect37

private def semanticRows38 : List (ℕ × PairScoredRow 25 6 103 103 0x1) := [
    (141730044000000000000, PairScoredRow.ofIntegerProfileGap 0x1 (-7) (fun p => (p.testBit 0).toNat)),
    (69195036000000000000, PairScoredRow.ofIntegerProfileGap 0x1 (-8) (fun p => (p.testBit 2).toNat)),
    (78885720000000000000, PairScoredRow.ofCut 0x1 0x0 0x7777777677767660 0x0),
    (124185406200, PairScoredRow.ofMoment 0x1 [(0x4, -3181), (0x5, -2067), (0x6, -2067), (0x8, 13045), (0x9, 8475), (0xa, 8475), (0xc, -342), (0xd, 1228), (0xe, 1228), (0x10, 25043), (0x11, 16270), (0x12, 16270), (0x14, -757), (0x15, 2722), (0x16, 2722), (0x18, -1319), (0x19, 4742), (0x1a, 4742), (0x1c, 27034), (0x1d, 38458), (0x1e, 38458), (0x20, -34907), (0x21, -22679), (0x22, -22679), (0x24, 1319), (0x25, -4742), (0x26, -4742), (0x28, 757), (0x29, -2722), (0x2a, -2722), (0x2c, -19395), (0x2d, -27591), (0x2e, -27591), (0x30, 342), (0x31, -1228), (0x32, -1228), (0x34, -10103), (0x35, -14372), (0x36, -14372), (0x38, 2464), (0x39, 3505), (0x3a, 3505)]),
    (62057675400, PairScoredRow.ofMoment 0x1 [(0x1, -7370), (0x2, 7370), (0x5, -1421), (0x6, 1421), (0x9, -1421), (0xa, 1421), (0xd, -27097), (0xe, 27097), (0x11, -1421), (0x12, 1421), (0x15, -27097), (0x16, 27097), (0x19, -27097), (0x1a, 27097), (0x1d, 9416), (0x1e, -9416), (0x21, -1421), (0x22, 1421), (0x25, -27097), (0x26, 27097), (0x29, -27097), (0x2a, 27097), (0x2d, 9416), (0x2e, -9416), (0x31, -27097), (0x32, 27097), (0x35, 9416), (0x36, -9416), (0x39, 9416), (0x3a, -9416), (0x3d, -13326), (0x3e, 13326)]),
    (285997547400, PairScoredRow.ofMoment 0x1 [(0x5, 26467), (0x6, -26467), (0x9, 6035), (0xa, -6035), (0xd, -10211), (0xe, 10211), (0x11, -4468), (0x12, 4468), (0x15, -6911), (0x16, 6911), (0x19, -492), (0x1a, 492), (0x1d, -40075), (0x1e, 40075), (0x21, -28034), (0x22, 28034), (0x25, 492), (0x26, -492), (0x29, 6911), (0x2a, -6911), (0x2d, -6387), (0x2e, 6387), (0x31, 10211), (0x32, -10211), (0x35, 8627), (0x36, -8627), (0x39, 37834), (0x3a, -37834)]),
    (94391315400, PairScoredRow.ofMoment 0x1 [(0x1, 7053), (0x2, -7053), (0x5, 13868), (0x6, -13868), (0x9, 13868), (0xa, -13868), (0xd, 25277), (0xe, -25277), (0x11, 13868), (0x12, -13868), (0x15, 25277), (0x16, -25277), (0x19, 25277), (0x1a, -25277), (0x1d, 8844), (0x1e, -8844), (0x21, 13868), (0x22, -13868), (0x25, 25277), (0x26, -25277), (0x29, 25277), (0x2a, -25277), (0x2d, 8844), (0x2e, -8844), (0x31, 25277), (0x32, -25277), (0x35, 8844), (0x36, -8844), (0x39, 8844), (0x3a, -8844), (0x3d, 5890), (0x3e, -5890)])
  ]

private theorem pairDataCorrect38 : semanticRows38.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData38 := by rfl

theorem coreGroup38 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group38.group.evaluate B (degreePrunedRootSource B 6 0x1) = Erdos23Certificate103R1H8Core.g38 B := by
  change (EvaluatedRootGroup.prunedPair 0x1 semanticRows38).evaluate B _ = _
  exact core_pairScore 0x1 semanticRows38 B _ _ pairDataCorrect38

theorem corePinnedGroup38 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g38 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x1) Erdos23Certificate103R1H8Core.pairData38 v := by
  rw [← coreGroup38 B]
  change (EvaluatedRootGroup.prunedPair 0x1 semanticRows38).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x1 semanticRows38 B _ pivot pairDataCorrect38

private def semanticRows39 : List (ℕ × PairScoredRow 25 6 103 103 0xc) := [
    (2691634050000000000000, PairScoredRow.ofIntegerProfileGap 0xc (-8) (fun p => (p.testBit 4).toNat)),
    (165970291500000000000, PairScoredRow.ofCut 0xc 0x0 0x153f143c143c1428 0x0),
    (1102501039500000000000, PairScoredRow.ofCut 0xc 0x3a 0x2000320032103b 0x0),
    (896261017500000000000, PairScoredRow.ofCut 0xc 0x3 0x1537153015301110 0x0),
    (131471422200, PairScoredRow.ofMoment 0xc [(0x11, 5653), (0x12, 47524), (0x13, -11373), (0x14, -47524), (0x15, 8955), (0x18, -5653), (0x1a, -8955), (0x1c, 11373), (0x21, -5653), (0x22, -47524), (0x23, 11373), (0x24, 47524), (0x25, -8955), (0x28, 5653), (0x2a, 8955), (0x2c, -11373)]),
    (1227237397200, PairScoredRow.ofMoment 0xc [(0x1, -6839), (0x2, 3176), (0x3, -9503), (0x4, -3176), (0x5, -25980), (0x8, 6839), (0xa, 25980), (0xc, 9503), (0x11, -26082), (0x12, 12111), (0x13, -6926), (0x14, -12111), (0x15, -18934), (0x18, 26082), (0x1a, 18934), (0x1c, 6926), (0x21, -26082), (0x22, 12111), (0x23, -6926), (0x24, -12111), (0x25, -18934), (0x28, 26082), (0x2a, 18934), (0x2c, 6926), (0x31, -37192), (0x32, 17270), (0x33, -1870), (0x34, -17270), (0x35, -5112), (0x38, 37192), (0x3a, 5112), (0x3c, 1870)]),
    (742530294000, PairScoredRow.ofMoment 0xc [(0x1, -8361), (0x2, 21258), (0x3, -3121), (0x4, -21258), (0x5, 7167), (0x8, 8361), (0xa, -7167), (0xc, 3121), (0x11, 11458), (0x12, -29131), (0x13, -5112), (0x14, 29131), (0x15, 11741), (0x18, -11458), (0x1a, -11741), (0x1c, 5112), (0x21, 11458), (0x22, -29131), (0x23, -5112), (0x24, 29131), (0x25, 11741), (0x28, -11458), (0x2a, -11741), (0x2c, 5112), (0x31, 13544), (0x32, -34433), (0x33, 11007), (0x34, 34433), (0x35, -25280), (0x38, -13544), (0x3a, 25280), (0x3c, -11007)]),
    (213947071200, PairScoredRow.ofMoment 0xc [(0x0, -5934), (0x1, -39446), (0x2, -39446), (0x3, 9432), (0x4, -39446), (0x5, 9432), (0x8, -39446), (0xa, 9432), (0xc, 9432), (0x10, 20701), (0x11, 12812), (0x12, 12812), (0x13, -700), (0x14, 12812), (0x15, -700), (0x18, 12812), (0x1a, -700), (0x1c, -700), (0x20, 20701), (0x21, 12812), (0x22, 12812), (0x23, -700), (0x24, 12812), (0x25, -700), (0x28, 12812), (0x2a, -700), (0x2c, -700), (0x30, 1847), (0x31, 11183), (0x32, 11183), (0x33, 13295), (0x34, 11183), (0x35, 13295), (0x38, 11183), (0x3a, 13295), (0x3c, 13295)]),
    (858071597400, PairScoredRow.ofMoment 0xc [(0x1, -19202), (0x2, 5837), (0x3, -6301), (0x4, -5837), (0x5, -11804), (0x8, 19202), (0xa, 11804), (0xc, 6301), (0x11, -27081), (0x12, 8232), (0x13, -16133), (0x14, -8232), (0x15, -30225), (0x18, 27081), (0x1a, 30225), (0x1c, 16133), (0x21, -27081), (0x22, 8232), (0x23, -16133), (0x24, -8232), (0x25, -30225), (0x28, 27081), (0x2a, 30225), (0x2c, 16133), (0x31, 8701), (0x32, -2645), (0x33, 9245), (0x34, 2645), (0x35, 17321), (0x38, -8701), (0x3a, -17321), (0x3c, -9245)]),
    (103538523600, PairScoredRow.ofMoment 0xc [(0x0, 47596), (0x1, -5857), (0x2, -5857), (0x3, 5879), (0x4, -5857), (0x5, 5879), (0x8, -5857), (0xa, 5879), (0xc, 5879), (0x10, -51128), (0x11, -3974), (0x12, -3974), (0x13, 7043), (0x14, -3974), (0x15, 7043), (0x18, -3974), (0x1a, 7043), (0x1c, 7043), (0x20, -51128), (0x21, -3974), (0x22, -3974), (0x23, 7043), (0x24, -3974), (0x25, 7043), (0x28, -3974), (0x2a, 7043), (0x2c, 7043), (0x30, 8234), (0x31, -12909), (0x32, -12909), (0x33, -15601), (0x34, -12909), (0x35, -15601), (0x38, -12909), (0x3a, -15601), (0x3c, -15601)])
  ]

private theorem pairDataCorrect39 : semanticRows39.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData39 := by rfl

theorem coreGroup39 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group39.group.evaluate B (degreePrunedRootSource B 6 0xc) = Erdos23Certificate103R1H8Core.g39 B := by
  change (EvaluatedRootGroup.prunedPair 0xc semanticRows39).evaluate B _ = _
  exact core_pairScore 0xc semanticRows39 B _ _ pairDataCorrect39

theorem corePinnedGroup39 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g39 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0xc) Erdos23Certificate103R1H8Core.pairData39 v := by
  rw [← coreGroup39 B]
  change (EvaluatedRootGroup.prunedPair 0xc semanticRows39).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0xc semanticRows39 B _ pivot pairDataCorrect39

private def semanticRows40 : List (ℕ × PairScoredRow 25 6 103 103 0x44c) := [
    (181086264000000000000, PairScoredRow.ofIntegerProfileGap 0x44c (-12) (fun p => ((p.testBit 0).toNat : ℤ) + (p.testBit 3).toNat)),
    (354879606000000000000, PairScoredRow.ofCut 0x44c 0x3e 0x3f 0x0),
    (244294476000000000000, PairScoredRow.ofCut 0x44c 0x3a 0x1010101010103a 0x0),
    (388663315200, PairScoredRow.ofMoment 0x44c [(0x0, -50508), (0x1, 5970), (0x2, -26326), (0x3, 16152), (0x4, -26326), (0x5, 16152), (0x8, -5953), (0xa, -20292), (0xc, -20292), (0x10, -5953), (0x12, -20292), (0x14, -20292), (0x18, 21455), (0x1a, 10408), (0x1c, 10408), (0x20, -5953), (0x22, -20292), (0x24, -20292), (0x28, 21455), (0x2a, 10408), (0x2c, 10408), (0x30, 21455), (0x32, 10408), (0x34, 10408), (0x38, -25153), (0x3a, 11511), (0x3c, 11511)]),
    (97357356000, PairScoredRow.ofMoment 0x44c [(0x0, 23822), (0x1, -12388), (0x2, 27161), (0x3, 20346), (0x4, 27161), (0x5, 20346), (0x8, -10372), (0xa, -1020), (0xc, -1020), (0x10, -10372), (0x12, -1020), (0x14, -1020), (0x18, -22766), (0x1a, -12809), (0x1c, -12809), (0x20, -10372), (0x22, -1020), (0x24, -1020), (0x28, -22766), (0x2a, -12809), (0x2c, -12809), (0x30, -22766), (0x32, -12809), (0x34, -12809), (0x38, -59390), (0x3a, -17032), (0x3c, -17032)]),
    (256506667200, PairScoredRow.ofMoment 0x44c [(0x0, 19128), (0x1, 16680), (0x2, -5899), (0x3, -20451), (0x4, -5899), (0x5, -20451), (0x8, 33165), (0xa, 13045), (0xc, 13045), (0x10, 33165), (0x12, 13045), (0x14, 13045), (0x18, 7327), (0x1a, -19506), (0x1c, -19506), (0x20, 33165), (0x22, 13045), (0x24, 13045), (0x28, 7327), (0x2a, -19506), (0x2c, -19506), (0x30, 7327), (0x32, -19506), (0x34, -19506), (0x38, -35165), (0x3a, 14975), (0x3c, 14975)]),
    (92868040800, PairScoredRow.ofMoment 0x44c [(0xa, -6531), (0xc, 6531), (0x12, 48021), (0x14, -48021), (0x1a, -19833), (0x1c, 19833), (0x22, -41490), (0x24, 41490), (0x2a, 22954), (0x2c, -22954), (0x32, -3122), (0x34, 3122)]),
    (277271826000000000000, PairScoredRow.ofCut 0x44c 0x1 0x1515150115010114 0x0),
    (108446750400, PairScoredRow.ofMoment 0x44c [(0x2, 60175), (0x3, 16377), (0x4, -60175), (0x5, -16377), (0xa, -9038), (0xc, 9038), (0x12, -9038), (0x14, 9038), (0x1a, -6585), (0x1c, 6585), (0x22, -9038), (0x24, 9038), (0x2a, -6585), (0x2c, 6585), (0x32, -6585), (0x34, 6585), (0x3a, 27123), (0x3c, -27123)]),
    (33406027200, PairScoredRow.ofMoment 0x44c [(0x0, 36228), (0x1, 8690), (0x2, 31107), (0x3, 11740), (0x4, 31107), (0x5, 11740), (0x8, 5293), (0xa, -3301), (0xc, -3301), (0x10, 5293), (0x12, -3301), (0x14, -3301), (0x18, 27410), (0x1a, -14803), (0x1c, -14803), (0x20, 5293), (0x22, -3301), (0x24, -3301), (0x28, 27410), (0x2a, -14803), (0x2c, -14803), (0x30, 27410), (0x32, -14803), (0x34, -14803), (0x38, -22582), (0x3a, -32963), (0x3c, -32963)]),
    (32228973600, PairScoredRow.ofMoment 0x44c [(0x2, 47401), (0x3, 38729), (0x4, -47401), (0x5, -38729), (0xa, 1864), (0xc, -1864), (0x12, 1864), (0x14, -1864), (0x1a, -3045), (0x1c, 3045), (0x22, 1864), (0x24, -1864), (0x2a, -3045), (0x2c, 3045), (0x32, -3045), (0x34, 3045), (0x3a, 34856), (0x3c, -34856)])
  ]

private theorem pairDataCorrect40 : semanticRows40.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData40 := by rfl

theorem coreGroup40 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group40.group.evaluate B (degreePrunedRootSource B 6 0x44c) = Erdos23Certificate103R1H8Core.g40 B := by
  change (EvaluatedRootGroup.prunedPair 0x44c semanticRows40).evaluate B _ = _
  exact core_pairScore 0x44c semanticRows40 B _ _ pairDataCorrect40

theorem corePinnedGroup40 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g40 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x44c) Erdos23Certificate103R1H8Core.pairData40 v := by
  rw [← coreGroup40 B]
  change (EvaluatedRootGroup.prunedPair 0x44c semanticRows40).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x44c semanticRows40 B _ pivot pairDataCorrect40

private def semanticRows41 : List (ℕ × PairScoredRow 25 6 103 103 0x1e) := [
    (1493480826000000000000, PairScoredRow.ofIntegerProfileGap 0x1e (-6) (fun p => (p.testBit 0).toNat)),
    (403836079500000000000, PairScoredRow.ofCut 0x1e 0x3 0x111f111111171010 0x0),
    (34373916000, PairScoredRow.ofMoment 0x1e [(0x0, -27388), (0x1, 2134), (0x2, 2134), (0x3, 30424), (0x4, 2134), (0x8, 2134), (0xc, 30424), (0x10, -53920), (0x11, -5606), (0x12, -5606), (0x13, 16133), (0x14, -5606), (0x18, -5606), (0x1c, 16133), (0x20, -53920), (0x21, -5606), (0x22, -5606), (0x23, 16133), (0x24, -5606), (0x28, -5606), (0x2c, 16133), (0x30, 5352), (0x31, -7585), (0x32, -7585), (0x33, -2692), (0x34, -7585), (0x38, -7585), (0x3c, -2692)]),
    (177839661600, PairScoredRow.ofMoment 0x1e [(0x10, 54599), (0x11, 19825), (0x12, 19825), (0x13, 14947), (0x14, 19825), (0x18, 19825), (0x1c, 14947), (0x20, -54599), (0x21, -19825), (0x22, -19825), (0x23, -14947), (0x24, -19825), (0x28, -19825), (0x2c, -14947)]),
    (4454598600, PairScoredRow.ofMoment 0x1e [(0x1, 17688), (0x2, 17688), (0x3, 14117), (0x4, -17688), (0x8, -17688), (0xc, -14117), (0x11, -8194), (0x12, -8194), (0x13, -8367), (0x14, 8194), (0x18, 8194), (0x1c, 8367), (0x21, -8194), (0x22, -8194), (0x23, -8367), (0x24, 8194), (0x28, 8194), (0x2c, 8367), (0x31, 24786), (0x32, 24786), (0x33, 50376), (0x34, -24786), (0x38, -24786), (0x3c, -50376)])
  ]

private theorem pairDataCorrect41 : semanticRows41.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData41 := by rfl

theorem coreGroup41 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group41.group.evaluate B (degreePrunedRootSource B 6 0x1e) = Erdos23Certificate103R1H8Core.g41 B := by
  change (EvaluatedRootGroup.prunedPair 0x1e semanticRows41).evaluate B _ = _
  exact core_pairScore 0x1e semanticRows41 B _ _ pairDataCorrect41

theorem corePinnedGroup41 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g41 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x1e) Erdos23Certificate103R1H8Core.pairData41 v := by
  rw [← coreGroup41 B]
  change (EvaluatedRootGroup.prunedPair 0x1e semanticRows41).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x1e semanticRows41 B _ pivot pairDataCorrect41

private def semanticRows42 : List (ℕ × PairScoredRow 25 6 103 103 0x456) := [
    (442903680000000000000, PairScoredRow.ofIntegerProfileGap 0x456 (-5) (fun p => (p.testBit 0).toNat)),
    (137133792000000000000, PairScoredRow.ofCut 0x456 0x3 0x1115111111111010 0x0),
    (807545448000000000000, PairScoredRow.ofCut 0x456 0xd 0x11501050105000d 0x0),
    (923774788800, PairScoredRow.ofMoment 0x456 [(0x10, -35248), (0x12, -30756), (0x14, 4576), (0x18, 8799), (0x1c, -52089), (0x20, 35248), (0x22, 30756), (0x24, -4576), (0x28, -8799), (0x2c, 52089)]),
    (738074563200, PairScoredRow.ofMoment 0x456 [(0x0, -43449), (0x1, 3595), (0x2, -7000), (0x3, -24656), (0x4, -5423), (0x8, -785), (0x9, 1253), (0xc, -2750), (0x10, 10833), (0x12, 10459), (0x14, -6998), (0x18, -12720), (0x1c, -7558), (0x20, 10833), (0x22, 10459), (0x24, -6998), (0x28, -12720), (0x2c, -7558), (0x30, -14249), (0x32, -8179), (0x34, 45325), (0x38, 3779), (0x3c, 63838)]),
    (92779718400, PairScoredRow.ofMoment 0x456 [(0x0, -8740), (0x1, 35830), (0x2, -7568), (0x3, -4560), (0x4, 4995), (0x8, -11879), (0x9, 4411), (0xc, -2128), (0x10, -7269), (0x12, -37783), (0x14, 31479), (0x18, -13034), (0x1c, 31714), (0x20, -7269), (0x22, -37783), (0x24, 31479), (0x28, -13034), (0x2c, 31714), (0x30, -14912), (0x32, 10636), (0x34, 9378), (0x38, -13450), (0x3c, -21756)]),
    (76524048000, PairScoredRow.ofMoment 0x456 [(0x0, -15570), (0x1, -35478), (0x2, -26445), (0x3, 33514), (0x4, -17932), (0x8, 4959), (0x9, 34924), (0xc, -21318), (0x10, -6818), (0x12, -5516), (0x14, -17531), (0x18, -3896), (0x1c, -61), (0x20, -6818), (0x22, -5516), (0x24, -17531), (0x28, -3896), (0x2c, -61), (0x30, -1692), (0x32, 3109), (0x34, -60433), (0x38, 8910), (0x3c, 10641)]),
    (1592027222400, PairScoredRow.ofMoment 0x456 [(0x0, 10622), (0x1, -10887), (0x2, -26422), (0x3, -14708), (0x4, -4279), (0x8, 43798), (0x9, -11007), (0xc, -15242), (0x10, 29095), (0x12, 15843), (0x14, -6417), (0x18, 16028), (0x1c, -21657), (0x20, 29095), (0x22, 15843), (0x24, -6417), (0x28, 16028), (0x2c, -21657), (0x30, 31657), (0x32, -10323), (0x34, 10958), (0x38, 27261), (0x3c, 29378)])
  ]

private theorem pairDataCorrect42 : semanticRows42.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData42 := by rfl

theorem coreGroup42 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group42.group.evaluate B (degreePrunedRootSource B 6 0x456) = Erdos23Certificate103R1H8Core.g42 B := by
  change (EvaluatedRootGroup.prunedPair 0x456 semanticRows42).evaluate B _ = _
  exact core_pairScore 0x456 semanticRows42 B _ _ pairDataCorrect42

theorem corePinnedGroup42 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g42 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x456) Erdos23Certificate103R1H8Core.pairData42 v := by
  rw [← coreGroup42 B]
  change (EvaluatedRootGroup.prunedPair 0x456 semanticRows42).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x456 semanticRows42 B _ pivot pairDataCorrect42

private def semanticRows43 : List (ℕ × PairScoredRow 25 6 103 103 0x4a0) := [
    (1037158776000000000000, PairScoredRow.ofIntegerProfileGap 0x4a0 (-6) (fun p => (p.testBit 0).toNat)),
    (227595027600, PairScoredRow.ofMoment 0x4a0 [(0x0, -16440), (0x1, 5541), (0x2, 5541), (0x3, -23806), (0x4, 5541), (0x5, -23806), (0x6, -23806), (0x7, 18523), (0x8, 5541), (0x9, -23806), (0xa, -23806), (0xb, 18523), (0x10, 5541), (0x11, -23806), (0x14, -23806), (0x15, 18523), (0x18, -23806), (0x19, 18523), (0x20, 5541), (0x22, -23806), (0x24, -23806), (0x26, 18523), (0x28, -23806), (0x2a, 18523), (0x30, -23806), (0x34, 18523), (0x38, 18523)]),
    (253073815500000000000, PairScoredRow.ofCut 0x4a0 0x3f 0x1011101130337 0x0)
  ]

private theorem pairDataCorrect43 : semanticRows43.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData43 := by rfl

theorem coreGroup43 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group43.group.evaluate B (degreePrunedRootSource B 6 0x4a0) = Erdos23Certificate103R1H8Core.g43 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a0 semanticRows43).evaluate B _ = _
  exact core_pairScore 0x4a0 semanticRows43 B _ _ pairDataCorrect43

theorem corePinnedGroup43 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g43 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x4a0) Erdos23Certificate103R1H8Core.pairData43 v := by
  rw [← coreGroup43 B]
  change (EvaluatedRootGroup.prunedPair 0x4a0 semanticRows43).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x4a0 semanticRows43 B _ pivot pairDataCorrect43

private def semanticRows44 : List (ℕ × PairScoredRow 25 6 103 103 0x44b) := [
    (25462196400000000000, PairScoredRow.ofCut 0x44b 0x1 0x5555555455545440 0x0),
    (18226240200000000000, PairScoredRow.ofCut 0x44b 0x1e 0x115155500000002 0x1)
  ]

private theorem pairDataCorrect44 : semanticRows44.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData44 := by rfl

theorem coreGroup44 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group44.group.evaluate B (degreePrunedRootSource B 6 0x44b) = Erdos23Certificate103R1H8Core.g44 B := by
  change (EvaluatedRootGroup.prunedPair 0x44b semanticRows44).evaluate B _ = _
  exact core_pairScore 0x44b semanticRows44 B _ _ pairDataCorrect44

theorem corePinnedGroup44 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g44 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x44b) Erdos23Certificate103R1H8Core.pairData44 v := by
  rw [← coreGroup44 B]
  change (EvaluatedRootGroup.prunedPair 0x44b semanticRows44).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x44b semanticRows44 B _ pivot pairDataCorrect44

private def semanticRows45 : List (ℕ × PairScoredRow 25 6 103 103 0x1df8) := [
    (17186116800, PairScoredRow.ofMoment 0x1df8 [(0x1, -26057), (0x2, -26057), (0x3, 27179), (0x4, -26057), (0x5, 27179), (0x6, 27179), (0x7, -27331), (0x8, 26057), (0x10, 26057), (0x18, -27179), (0x20, 26057), (0x28, -27179), (0x30, -27179), (0x38, 27331)]),
    (44054141600, PairScoredRow.ofMoment 0x1df8 [(0x1, -30215), (0x2, -30215), (0x3, 1993), (0x4, -30215), (0x5, 1993), (0x6, 1993), (0x7, -47427), (0x8, 30215), (0x10, 30215), (0x18, -1993), (0x20, 30215), (0x28, -1993), (0x30, -1993), (0x38, 47427)])
  ]

private theorem pairDataCorrect45 : semanticRows45.map (fun (weight,row) =>
    (weight, fun key => row.evaluate (proofKey key))) = Erdos23Certificate103R1H8Core.pairData45 := by rfl

theorem coreGroup45 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group45.group.evaluate B (degreePrunedRootSource B 6 0x1df8) = Erdos23Certificate103R1H8Core.g45 B := by
  change (EvaluatedRootGroup.prunedPair 0x1df8 semanticRows45).evaluate B _ = _
  exact core_pairScore 0x1df8 semanticRows45 B _ _ pairDataCorrect45

theorem corePinnedGroup45 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Core.g45 B = ∑ v : Fin 8, Erd23Core.pairScorePinned B (Erd23Core.matrix 6 0x1df8) Erdos23Certificate103R1H8Core.pairData45 v := by
  rw [← coreGroup45 B]
  change (EvaluatedRootGroup.prunedPair 0x1df8 semanticRows45).evaluate B _ = _
  rw [← sum_pairScoreSlice]
  apply Finset.sum_congr rfl
  intro pivot _
  exact core_pairScorePinned 0x1df8 semanticRows45 B _ pivot pairDataCorrect45

theorem coreGroup46 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group46.group.evaluate B (degreePrunedRootSource B 5 0x1) = Erdos23Certificate103R1H8Core.g46 B := by
  unfold Erdos23Certificate103R1H8Group46.group Erdos23Certificate103R1H8Core.g46
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData46, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup47 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group47.group.evaluate B (degreePrunedRootSource B 5 0x4d) = Erdos23Certificate103R1H8Core.g47 B := by
  unfold Erdos23Certificate103R1H8Group47.group Erdos23Certificate103R1H8Core.g47
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData47, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup48 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group48.group.evaluate B (degreePrunedRootSource B 5 0x56) = Erdos23Certificate103R1H8Core.g48 B := by
  unfold Erdos23Certificate103R1H8Group48.group Erdos23Certificate103R1H8Core.g48
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData48, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup49 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group49.group.evaluate B (degreePrunedRootSource B 5 0x1e) = Erdos23Certificate103R1H8Core.g49 B := by
  unfold Erdos23Certificate103R1H8Group49.group Erdos23Certificate103R1H8Core.g49
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData49, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup50 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group50.group.evaluate B (degreePrunedRootSource B 5 0x3) = Erdos23Certificate103R1H8Core.g50 B := by
  unfold Erdos23Certificate103R1H8Group50.group Erdos23Certificate103R1H8Core.g50
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData50, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup51 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group51.group.evaluate B (degreePrunedRootSource B 5 0xb) = Erdos23Certificate103R1H8Core.g51 B := by
  unfold Erdos23Certificate103R1H8Group51.group Erdos23Certificate103R1H8Core.g51
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData51, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreGroup52 (B : AdjMatrix 8) :
    Erdos23Certificate103R1H8Group52.group.evaluate B (degreePrunedRootSource B 5 0xd) = Erdos23Certificate103R1H8Core.g52 B := by
  unfold Erdos23Certificate103R1H8Group52.group Erdos23Certificate103R1H8Core.g52
  apply core_plainScore
  intro r
  first | rfl | simp only [Erdos23Certificate103R1H8Core.plainData52, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm, core_oneMomentTerm] <;> rfl

theorem coreBlock0 (B : AdjMatrix 8) : block0 B = Erdos23Certificate103R1H8Core.b0 B := by
  change Erdos23Certificate103R1H8Group0.group.evaluate B (degreePrunedRootSource B 4 0x1) + (Erdos23Certificate103R1H8Group1.group.evaluate B (degreePrunedRootSource B 4 0x3) + (Erdos23Certificate103R1H8Group2.group.evaluate B (degreePrunedRootSource B 4 0xb) + 0)) = Erdos23Certificate103R1H8Core.g0 B + (Erdos23Certificate103R1H8Core.g1 B + (Erdos23Certificate103R1H8Core.g2 B + 0))
  have h := congrArg₂ Int.add (coreGroup0 B) (congrArg₂ Int.add (coreGroup1 B) (congrArg₂ Int.add (coreGroup2 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock1 (B : AdjMatrix 8) : block1 B = Erdos23Certificate103R1H8Core.b1 B := by
  change Erdos23Certificate103R1H8Group3.group.evaluate B (degreePrunedRootSource B 5 0x0) + 0 = Erdos23Certificate103R1H8Core.g3 B + 0
  have h := congrArg₂ Int.add (coreGroup3 B) ((rfl : (0 : Int) = 0))
  exact h

theorem coreBlock2 (B : AdjMatrix 8) : block2 B = Erdos23Certificate103R1H8Core.b2 B := by
  change Erdos23Certificate103R1H8Group4.group.evaluate B (degreePrunedRootSource B 5 0x4b) + (Erdos23Certificate103R1H8Group5.group.evaluate B (degreePrunedRootSource B 5 0xc) + (Erdos23Certificate103R1H8Group6.group.evaluate B (degreePrunedRootSource B 5 0x4c) + 0)) = Erdos23Certificate103R1H8Core.g4 B + (Erdos23Certificate103R1H8Core.g5 B + (Erdos23Certificate103R1H8Core.g6 B + 0))
  have h := congrArg₂ Int.add (coreGroup4 B) (congrArg₂ Int.add (coreGroup5 B) (congrArg₂ Int.add (coreGroup6 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock3 (B : AdjMatrix 8) : block3 B = Erdos23Certificate103R1H8Core.b3 B := by
  change Erdos23Certificate103R1H8Group7.group.evaluate B (degreePrunedRootSource B 5 0xde) + 0 = Erdos23Certificate103R1H8Core.g7 B + 0
  have h := congrArg₂ Int.add (coreGroup7 B) ((rfl : (0 : Int) = 0))
  exact h

theorem coreBlock4 (B : AdjMatrix 8) : block4 B = Erdos23Certificate103R1H8Core.b4 B := by
  change Erdos23Certificate103R1H8Group8.group.evaluate B (degreePrunedRootSource B 6 0x0) + 0 = Erdos23Certificate103R1H8Core.g8 B + 0
  have h := congrArg₂ Int.add (coreGroup8 B) ((rfl : (0 : Int) = 0))
  exact h

theorem coreBlock5 (B : AdjMatrix 8) : block5 B = Erdos23Certificate103R1H8Core.b5 B := by
  change Erdos23Certificate103R1H8Group9.group.evaluate B (degreePrunedRootSource B 6 0x3) + (Erdos23Certificate103R1H8Group10.group.evaluate B (degreePrunedRootSource B 6 0xb) + (Erdos23Certificate103R1H8Group11.group.evaluate B (degreePrunedRootSource B 6 0x4b) + 0)) = Erdos23Certificate103R1H8Core.g9 B + (Erdos23Certificate103R1H8Core.g10 B + (Erdos23Certificate103R1H8Core.g11 B + 0))
  have h := congrArg₂ Int.add (coreGroup9 B) (congrArg₂ Int.add (coreGroup10 B) (congrArg₂ Int.add (coreGroup11 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock6 (B : AdjMatrix 8) : block6 B = Erdos23Certificate103R1H8Core.b6 B := by
  change Erdos23Certificate103R1H8Group12.group.evaluate B (degreePrunedRootSource B 6 0x4c) + (Erdos23Certificate103R1H8Group13.group.evaluate B (degreePrunedRootSource B 6 0xd) + (Erdos23Certificate103R1H8Group14.group.evaluate B (degreePrunedRootSource B 6 0x4d) + 0)) = Erdos23Certificate103R1H8Core.g12 B + (Erdos23Certificate103R1H8Core.g13 B + (Erdos23Certificate103R1H8Core.g14 B + 0))
  have h := congrArg₂ Int.add (coreGroup12 B) (congrArg₂ Int.add (coreGroup13 B) (congrArg₂ Int.add (coreGroup14 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock7 (B : AdjMatrix 8) : block7 B = Erdos23Certificate103R1H8Core.b7 B := by
  change Erdos23Certificate103R1H8Group15.group.evaluate B (degreePrunedRootSource B 6 0x44d) + (Erdos23Certificate103R1H8Group16.group.evaluate B (degreePrunedRootSource B 6 0x56) + (Erdos23Certificate103R1H8Group17.group.evaluate B (degreePrunedRootSource B 6 0x5e) + 0)) = Erdos23Certificate103R1H8Core.g15 B + (Erdos23Certificate103R1H8Core.g16 B + (Erdos23Certificate103R1H8Core.g17 B + 0))
  have h := congrArg₂ Int.add (coreGroup15 B) (congrArg₂ Int.add (coreGroup16 B) (congrArg₂ Int.add (coreGroup17 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock8 (B : AdjMatrix 8) : block8 B = Erdos23Certificate103R1H8Core.b8 B := by
  change Erdos23Certificate103R1H8Group18.group.evaluate B (degreePrunedRootSource B 6 0x454) + (Erdos23Certificate103R1H8Group19.group.evaluate B (degreePrunedRootSource B 6 0x455) + (Erdos23Certificate103R1H8Group20.group.evaluate B (degreePrunedRootSource B 6 0x45e) + 0)) = Erdos23Certificate103R1H8Core.g18 B + (Erdos23Certificate103R1H8Core.g19 B + (Erdos23Certificate103R1H8Core.g20 B + 0))
  have h := congrArg₂ Int.add (coreGroup18 B) (congrArg₂ Int.add (coreGroup19 B) (congrArg₂ Int.add (coreGroup20 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock9 (B : AdjMatrix 8) : block9 B = Erdos23Certificate103R1H8Core.b9 B := by
  change Erdos23Certificate103R1H8Group21.group.evaluate B (degreePrunedRootSource B 6 0x4a1) + (Erdos23Certificate103R1H8Group22.group.evaluate B (degreePrunedRootSource B 6 0x4a3) + (Erdos23Certificate103R1H8Group23.group.evaluate B (degreePrunedRootSource B 6 0x49e) + 0)) = Erdos23Certificate103R1H8Core.g21 B + (Erdos23Certificate103R1H8Core.g22 B + (Erdos23Certificate103R1H8Core.g23 B + 0))
  have h := congrArg₂ Int.add (coreGroup21 B) (congrArg₂ Int.add (coreGroup22 B) (congrArg₂ Int.add (coreGroup23 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock10 (B : AdjMatrix 8) : block10 B = Erdos23Certificate103R1H8Core.b10 B := by
  change Erdos23Certificate103R1H8Group24.group.evaluate B (degreePrunedRootSource B 6 0xde) + (Erdos23Certificate103R1H8Group25.group.evaluate B (degreePrunedRootSource B 6 0x4de) + (Erdos23Certificate103R1H8Group26.group.evaluate B (degreePrunedRootSource B 6 0x4ac) + 0)) = Erdos23Certificate103R1H8Core.g24 B + (Erdos23Certificate103R1H8Core.g25 B + (Erdos23Certificate103R1H8Core.g26 B + 0))
  have h := congrArg₂ Int.add (coreGroup24 B) (congrArg₂ Int.add (coreGroup25 B) (congrArg₂ Int.add (coreGroup26 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock11 (B : AdjMatrix 8) : block11 B = Erdos23Certificate103R1H8Core.b11 B := by
  change Erdos23Certificate103R1H8Group27.group.evaluate B (degreePrunedRootSource B 6 0xec) + (Erdos23Certificate103R1H8Group28.group.evaluate B (degreePrunedRootSource B 6 0x4ec) + (Erdos23Certificate103R1H8Group29.group.evaluate B (degreePrunedRootSource B 6 0x4ad) + 0)) = Erdos23Certificate103R1H8Core.g27 B + (Erdos23Certificate103R1H8Core.g28 B + (Erdos23Certificate103R1H8Core.g29 B + 0))
  have h := congrArg₂ Int.add (coreGroup27 B) (congrArg₂ Int.add (coreGroup28 B) (congrArg₂ Int.add (coreGroup29 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock12 (B : AdjMatrix 8) : block12 B = Erdos23Certificate103R1H8Core.b12 B := by
  change Erdos23Certificate103R1H8Group30.group.evaluate B (degreePrunedRootSource B 6 0xce0) + (Erdos23Certificate103R1H8Group31.group.evaluate B (degreePrunedRootSource B 6 0xce2) + (Erdos23Certificate103R1H8Group32.group.evaluate B (degreePrunedRootSource B 6 0xce6) + 0)) = Erdos23Certificate103R1H8Core.g30 B + (Erdos23Certificate103R1H8Core.g31 B + (Erdos23Certificate103R1H8Core.g32 B + 0))
  have h := congrArg₂ Int.add (coreGroup30 B) (congrArg₂ Int.add (coreGroup31 B) (congrArg₂ Int.add (coreGroup32 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock13 (B : AdjMatrix 8) : block13 B = Erdos23Certificate103R1H8Core.b13 B := by
  change Erdos23Certificate103R1H8Group33.group.evaluate B (degreePrunedRootSource B 6 0xcde) + (Erdos23Certificate103R1H8Group34.group.evaluate B (degreePrunedRootSource B 6 0xcec) + (Erdos23Certificate103R1H8Group35.group.evaluate B (degreePrunedRootSource B 6 0xd70) + 0)) = Erdos23Certificate103R1H8Core.g33 B + (Erdos23Certificate103R1H8Core.g34 B + (Erdos23Certificate103R1H8Core.g35 B + 0))
  have h := congrArg₂ Int.add (coreGroup33 B) (congrArg₂ Int.add (coreGroup34 B) (congrArg₂ Int.add (coreGroup35 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock14 (B : AdjMatrix 8) : block14 B = Erdos23Certificate103R1H8Core.b14 B := by
  change Erdos23Certificate103R1H8Group36.group.evaluate B (degreePrunedRootSource B 6 0xd78) + (Erdos23Certificate103R1H8Group37.group.evaluate B (degreePrunedRootSource B 6 0xdf8) + (Erdos23Certificate103R1H8Group38.group.evaluate B (degreePrunedRootSource B 6 0x1) + 0)) = Erdos23Certificate103R1H8Core.g36 B + (Erdos23Certificate103R1H8Core.g37 B + (Erdos23Certificate103R1H8Core.g38 B + 0))
  have h := congrArg₂ Int.add (coreGroup36 B) (congrArg₂ Int.add (coreGroup37 B) (congrArg₂ Int.add (coreGroup38 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock15 (B : AdjMatrix 8) : block15 B = Erdos23Certificate103R1H8Core.b15 B := by
  change Erdos23Certificate103R1H8Group39.group.evaluate B (degreePrunedRootSource B 6 0xc) + (Erdos23Certificate103R1H8Group40.group.evaluate B (degreePrunedRootSource B 6 0x44c) + (Erdos23Certificate103R1H8Group41.group.evaluate B (degreePrunedRootSource B 6 0x1e) + 0)) = Erdos23Certificate103R1H8Core.g39 B + (Erdos23Certificate103R1H8Core.g40 B + (Erdos23Certificate103R1H8Core.g41 B + 0))
  have h := congrArg₂ Int.add (coreGroup39 B) (congrArg₂ Int.add (coreGroup40 B) (congrArg₂ Int.add (coreGroup41 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock16 (B : AdjMatrix 8) : block16 B = Erdos23Certificate103R1H8Core.b16 B := by
  change Erdos23Certificate103R1H8Group42.group.evaluate B (degreePrunedRootSource B 6 0x456) + (Erdos23Certificate103R1H8Group43.group.evaluate B (degreePrunedRootSource B 6 0x4a0) + (Erdos23Certificate103R1H8Group44.group.evaluate B (degreePrunedRootSource B 6 0x44b) + 0)) = Erdos23Certificate103R1H8Core.g42 B + (Erdos23Certificate103R1H8Core.g43 B + (Erdos23Certificate103R1H8Core.g44 B + 0))
  have h := congrArg₂ Int.add (coreGroup42 B) (congrArg₂ Int.add (coreGroup43 B) (congrArg₂ Int.add (coreGroup44 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock17 (B : AdjMatrix 8) : block17 B = Erdos23Certificate103R1H8Core.b17 B := by
  change Erdos23Certificate103R1H8Group45.group.evaluate B (degreePrunedRootSource B 6 0x1df8) + (Erdos23Certificate103R1H8Group46.group.evaluate B (degreePrunedRootSource B 5 0x1) + (Erdos23Certificate103R1H8Group47.group.evaluate B (degreePrunedRootSource B 5 0x4d) + 0)) = Erdos23Certificate103R1H8Core.g45 B + (Erdos23Certificate103R1H8Core.g46 B + (Erdos23Certificate103R1H8Core.g47 B + 0))
  have h := congrArg₂ Int.add (coreGroup45 B) (congrArg₂ Int.add (coreGroup46 B) (congrArg₂ Int.add (coreGroup47 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock18 (B : AdjMatrix 8) : block18 B = Erdos23Certificate103R1H8Core.b18 B := by
  change Erdos23Certificate103R1H8Group48.group.evaluate B (degreePrunedRootSource B 5 0x56) + (Erdos23Certificate103R1H8Group49.group.evaluate B (degreePrunedRootSource B 5 0x1e) + (Erdos23Certificate103R1H8Group50.group.evaluate B (degreePrunedRootSource B 5 0x3) + 0)) = Erdos23Certificate103R1H8Core.g48 B + (Erdos23Certificate103R1H8Core.g49 B + (Erdos23Certificate103R1H8Core.g50 B + 0))
  have h := congrArg₂ Int.add (coreGroup48 B) (congrArg₂ Int.add (coreGroup49 B) (congrArg₂ Int.add (coreGroup50 B) ((rfl : (0 : Int) = 0))))
  exact h

theorem coreBlock19 (B : AdjMatrix 8) : block19 B = Erdos23Certificate103R1H8Core.b19 B := by
  change Erdos23Certificate103R1H8Group51.group.evaluate B (degreePrunedRootSource B 5 0xb) + (Erdos23Certificate103R1H8Group52.group.evaluate B (degreePrunedRootSource B 5 0xd) + 0) = Erdos23Certificate103R1H8Core.g51 B + (Erdos23Certificate103R1H8Core.g52 B + 0)
  have h := congrArg₂ Int.add (coreGroup51 B) (congrArg₂ Int.add (coreGroup52 B) ((rfl : (0 : Int) = 0)))
  exact h

end Erdos23Certificate103R1H8
