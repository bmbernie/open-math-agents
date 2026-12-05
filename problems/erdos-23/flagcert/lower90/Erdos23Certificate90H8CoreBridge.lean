import Erdos23Certificate90H8CoreAutos1
import Erdos23Certificate90H8CoreAutos2
import Erdos23Certificate90H8CoreAutos3
import Erdos23Certificate90H8CoreAutos4
import Erdos23Certificate90H8CoreAutos5
import Erdos23Certificate90H8CoreAutos7
import Erdos23Certificate90H8CoreAutos8
import Erdos23Certificate90H8CoreAutos9
import Erdos23Certificate90H8CoreAutos10
import Erdos23Certificate90H8CoreAutos11
import Erdos23Certificate90H8CoreAutos12
import Erdos23Certificate90H8CoreAutos13
import Erdos23Certificate90H8CoreAutos14
import Erdos23Certificate90H8CoreAutos15
import Erdos23Certificate90H8CoreAutos16
import Erdos23Certificate90H8CoreAutos17
import Erdos23Certificate90H8CoreAutos18
import Erdos23Certificate90H8CoreAutos19
import Erdos23Certificate90H8CoreAutos20
import Erdos23Certificate90H8CoreAutos21
import Erdos23Certificate90H8CoreAutos22
import Erdos23Certificate90H8CoreAutos23
import Erdos23Certificate90H8CoreAutos24
import Erdos23Certificate90H8CoreAutos25
import Erdos23Certificate90H8CoreAutos26
import Erdos23Certificate90H8CoreAutos27
import Erdos23Certificate90H8CoreAutos28
import Erdos23Certificate90H8CoreAutos29
import Erdos23Certificate90H8CoreAutos30
import Erdos23Certificate90H8CoreAutos31
import Erdos23Certificate90H8CoreAutos32
import Erdos23Certificate90H8CoreAutos33
import Erdos23Certificate90H8CoreAutos34
import Erdos23Certificate90H8CoreAutos35
import Erdos23Certificate90H8CoreAutos36
import Erdos23Certificate90H8CoreAutos37
import Erdos23Certificate90H8CoreAutos38
import Erdos23Certificate90H8CoreAutos39
import Erdos23Certificate90H8CoreAutos40
import Erdos23Certificate90H8CoreAutos41
import Erdos23Certificate90H8CoreAutos42
import Erdos23Certificate90H8CoreAutos43
import Erdos23Certificate90H8CoreAutos44
import Erdos23Certificate90H8CoreAutos46
import Erdos23Certificate90H8CoreAutos47
import Erdos23Certificate90H8CoreAutos48
import Erdos23Certificate90H8CoreAutos49
import Erdos23Certificate90H8CoreAutos50
import Erdos23Certificate90H8CoreAutos51
import Erdos23Certificate90H8CoreAutos52
import Erdos23Certificate90H8CoreAutos53
import Erdos23Certificate90H8CoreAutos54
import Erdos23Certificate90H8Score
import Erdos23Certificate90H8CoreData
import FlagReplayCorePlain
import FlagReplayTaggedOrbit
import FlagReplayCoreTagModels

namespace Erdos23Certificate90H8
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

def rawGroup0 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group0.group.evaluate B (degreePrunedRootSource B 1 0x0)

theorem coreGroup0 (B : AdjMatrix 8) : rawGroup0 B = Erdos23Certificate90H8Core.g0 B := by
  unfold rawGroup0 Erdos23Certificate90H8Group0.group Erdos23Certificate90H8Core.g0
  apply core_plainScore
  intro r
  simp only [Erdos23Certificate90H8Core.data0, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm] <;> rfl

def rawGroup1 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group1.group.evaluate B (degreePrunedRootSource B 4 0x1)

theorem coreGroup1 (B : AdjMatrix 8) : rawGroup1 B = Erdos23Certificate90H8Core.g1 B := by
  unfold rawGroup1 Erdos23Certificate90H8Group1.group Erdos23Certificate90H8Core.g1
  apply core_plainScore
  intro r
  simp only [Erdos23Certificate90H8Core.data1, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm] <;> rfl

theorem tagGroup1 (B : AdjMatrix 8)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup1 B = Erdos23Certificate90H8Core.tg1 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 4 0x1 Erdos23Certificate90H8Core.autos1 Erdos23Certificate90H8Core.autOK1
  rw [coreGroup1 B]
  unfold Erdos23Certificate90H8Core.tg1 Erdos23Certificate90H8Core.g1
  exact (core_taggedPlainScore_eq B source.tags source.verified 0x1 Erdos23Certificate90H8Core.autos1 auto separate _).symm

def rawGroup2 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group2.group.evaluate B (degreePrunedRootSource B 5 0x0)

theorem coreGroup2 (B : AdjMatrix 8) : rawGroup2 B = Erdos23Certificate90H8Core.g2 B := by
  unfold rawGroup2 Erdos23Certificate90H8Group2.group Erdos23Certificate90H8Core.g2
  apply core_plainScore
  intro r
  simp only [Erdos23Certificate90H8Core.data2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm] <;> rfl

theorem tagGroup2 (B : AdjMatrix 8)
    (source : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) : rawGroup2 B = Erdos23Certificate90H8Core.tg2 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    source.tags source.recognized 0x0 (by decide +kernel)
  have auto := checkedAutos 5 0x0 Erdos23Certificate90H8Core.autos2 Erdos23Certificate90H8Core.autOK2
  rw [coreGroup2 B]
  unfold Erdos23Certificate90H8Core.tg2 Erdos23Certificate90H8Core.g2
  exact (core_taggedPlainScore_eq B source.tags source.verified 0x0 Erdos23Certificate90H8Core.autos2 auto separate _).symm

def rawGroup3 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group3.group.evaluate B (degreePrunedRootSource B 5 0x4c)

theorem coreGroup3 (B : AdjMatrix 8) : rawGroup3 B = Erdos23Certificate90H8Core.g3 B := by
  unfold rawGroup3 Erdos23Certificate90H8Group3.group Erdos23Certificate90H8Core.g3
  apply core_plainScore
  intro r
  simp only [Erdos23Certificate90H8Core.data3, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm] <;> rfl

theorem tagGroup3 (B : AdjMatrix 8)
    (source : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) : rawGroup3 B = Erdos23Certificate90H8Core.tg3 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    source.tags source.recognized 0x4c (by decide +kernel)
  have auto := checkedAutos 5 0x4c Erdos23Certificate90H8Core.autos3 Erdos23Certificate90H8Core.autOK3
  rw [coreGroup3 B]
  unfold Erdos23Certificate90H8Core.tg3 Erdos23Certificate90H8Core.g3
  exact (core_taggedPlainScore_eq B source.tags source.verified 0x4c Erdos23Certificate90H8Core.autos3 auto separate _).symm

def rawGroup4 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group4.group.evaluate B (degreePrunedRootSource B 5 0x4d)

theorem coreGroup4 (B : AdjMatrix 8) : rawGroup4 B = Erdos23Certificate90H8Core.g4 B := by
  unfold rawGroup4 Erdos23Certificate90H8Group4.group Erdos23Certificate90H8Core.g4
  apply core_plainScore
  intro r
  simp only [Erdos23Certificate90H8Core.data4, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm] <;> rfl

theorem tagGroup4 (B : AdjMatrix 8)
    (source : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) : rawGroup4 B = Erdos23Certificate90H8Core.tg4 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    source.tags source.recognized 0x4d (by decide +kernel)
  have auto := checkedAutos 5 0x4d Erdos23Certificate90H8Core.autos4 Erdos23Certificate90H8Core.autOK4
  rw [coreGroup4 B]
  unfold Erdos23Certificate90H8Core.tg4 Erdos23Certificate90H8Core.g4
  exact (core_taggedPlainScore_eq B source.tags source.verified 0x4d Erdos23Certificate90H8Core.autos4 auto separate _).symm

def rawGroup5 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group5.group.evaluate B (degreePrunedRootSource B 5 0x56)

theorem coreGroup5 (B : AdjMatrix 8) : rawGroup5 B = Erdos23Certificate90H8Core.g5 B := by
  unfold rawGroup5 Erdos23Certificate90H8Group5.group Erdos23Certificate90H8Core.g5
  apply core_plainScore
  intro r
  simp only [Erdos23Certificate90H8Core.data5, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, core_edgeTerm] <;> rfl

theorem tagGroup5 (B : AdjMatrix 8)
    (source : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) : rawGroup5 B = Erdos23Certificate90H8Core.tg5 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    source.tags source.recognized 0x56 (by decide +kernel)
  have auto := checkedAutos 5 0x56 Erdos23Certificate90H8Core.autos5 Erdos23Certificate90H8Core.autOK5
  rw [coreGroup5 B]
  unfold Erdos23Certificate90H8Core.tg5 Erdos23Certificate90H8Core.g5
  exact (core_taggedPlainScore_eq B source.tags source.verified 0x56 Erdos23Certificate90H8Core.autos5 auto separate _).symm

def rawGroup6 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group6.group.evaluate B (degreePrunedRootSource B 6 0x0)

def semanticRows6 : List (ℕ × PairScoredRow 25 6 90 90 0x0) := [
    (1146090127662561312000000000000, PairScoredRow.ofUpper 0x0),
    (20347770264366338640000000000000, PairScoredRow.ofCut 0x0 0x0 0xfffffffefffefee8 0x0)
  ]

theorem rowsOK6 : semanticRows6.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data6 := by
  simp only [semanticRows6, Erdos23Certificate90H8Core.data6, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup6 (B : AdjMatrix 8) : rawGroup6 B = Erdos23Certificate90H8Core.g6 B := by
  change (EvaluatedRootGroup.prunedPair 0x0 semanticRows6).evaluate B
    (degreePrunedRootSource B 6 0x0) = _
  exact core_pairScore 0x0 semanticRows6 B _ _ rowsOK6

def rawGroup7 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group7.group.evaluate B (degreePrunedRootSource B 6 0x1)

def semanticRows7 : List (ℕ × PairScoredRow 25 6 90 90 0x1) := [
    (50402212372967495040000000000000, PairScoredRow.ofLower 0x1),
    (121558789483427918160000000000000, PairScoredRow.ofCut 0x1 0x0 0x7777777677767660 0x0)
  ]

theorem rowsOK7 : semanticRows7.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data7 := by
  simp only [semanticRows7, Erdos23Certificate90H8Core.data7, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup7 (B : AdjMatrix 8) : rawGroup7 B = Erdos23Certificate90H8Core.g7 B := by
  change (EvaluatedRootGroup.prunedPair 0x1 semanticRows7).evaluate B
    (degreePrunedRootSource B 6 0x1) = _
  exact core_pairScore 0x1 semanticRows7 B _ _ rowsOK7

theorem tagGroup7 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup7 B = Erdos23Certificate90H8Core.tg7 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 6 0x1 Erdos23Certificate90H8Core.autos7 Erdos23Certificate90H8Core.autOK7
  rw [coreGroup7 B]
  unfold Erdos23Certificate90H8Core.tg7 Erdos23Certificate90H8Core.g7
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1 Erdos23Certificate90H8Core.autos7 auto separate _).symm

def rawGroup8 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group8.group.evaluate B (degreePrunedRootSource B 6 0xb)

def semanticRows8 : List (ℕ × PairScoredRow 25 6 90 90 0xb) := [
    (98373623192878682880000000000000, PairScoredRow.ofUpper 0xb)
  ]

theorem rowsOK8 : semanticRows8.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data8 := by
  simp only [semanticRows8, Erdos23Certificate90H8Core.data8, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup8 (B : AdjMatrix 8) : rawGroup8 B = Erdos23Certificate90H8Core.g8 B := by
  change (EvaluatedRootGroup.prunedPair 0xb semanticRows8).evaluate B
    (degreePrunedRootSource B 6 0xb) = _
  exact core_pairScore 0xb semanticRows8 B _ _ rowsOK8

theorem tagGroup8 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup8 B = Erdos23Certificate90H8Core.tg8 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xb (by decide +kernel)
  have auto := checkedAutos 6 0xb Erdos23Certificate90H8Core.autos8 Erdos23Certificate90H8Core.autOK8
  rw [coreGroup8 B]
  unfold Erdos23Certificate90H8Core.tg8 Erdos23Certificate90H8Core.g8
  exact (core_taggedPairScore_eq B source.tags source.verified 0xb Erdos23Certificate90H8Core.autos8 auto separate _).symm

def rawGroup9 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group9.group.evaluate B (degreePrunedRootSource B 6 0x4b)

def semanticRows9 : List (ℕ × PairScoredRow 25 6 90 90 0x4b) := [
    (24007853408652146880000000000000, PairScoredRow.ofLower 0x4b),
    (25884108792047610720000000000000, PairScoredRow.ofCut 0x4b 0x1e 0x115155700000002 0x0)
  ]

theorem rowsOK9 : semanticRows9.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data9 := by
  simp only [semanticRows9, Erdos23Certificate90H8Core.data9, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup9 (B : AdjMatrix 8) : rawGroup9 B = Erdos23Certificate90H8Core.g9 B := by
  change (EvaluatedRootGroup.prunedPair 0x4b semanticRows9).evaluate B
    (degreePrunedRootSource B 6 0x4b) = _
  exact core_pairScore 0x4b semanticRows9 B _ _ rowsOK9

theorem tagGroup9 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup9 B = Erdos23Certificate90H8Core.tg9 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4b (by decide +kernel)
  have auto := checkedAutos 6 0x4b Erdos23Certificate90H8Core.autos9 Erdos23Certificate90H8Core.autOK9
  rw [coreGroup9 B]
  unfold Erdos23Certificate90H8Core.tg9 Erdos23Certificate90H8Core.g9
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4b Erdos23Certificate90H8Core.autos9 auto separate _).symm

def rawGroup10 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group10.group.evaluate B (degreePrunedRootSource B 6 0x44b)

def semanticRows10 : List (ℕ × PairScoredRow 25 6 90 90 0x44b) := [
    (8363506919807660544000000000000, PairScoredRow.ofUpper 0x44b)
  ]

theorem rowsOK10 : semanticRows10.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data10 := by
  simp only [semanticRows10, Erdos23Certificate90H8Core.data10, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup10 (B : AdjMatrix 8) : rawGroup10 B = Erdos23Certificate90H8Core.g10 B := by
  change (EvaluatedRootGroup.prunedPair 0x44b semanticRows10).evaluate B
    (degreePrunedRootSource B 6 0x44b) = _
  exact core_pairScore 0x44b semanticRows10 B _ _ rowsOK10

theorem tagGroup10 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup10 B = Erdos23Certificate90H8Core.tg10 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x44b (by decide +kernel)
  have auto := checkedAutos 6 0x44b Erdos23Certificate90H8Core.autos10 Erdos23Certificate90H8Core.autOK10
  rw [coreGroup10 B]
  unfold Erdos23Certificate90H8Core.tg10 Erdos23Certificate90H8Core.g10
  exact (core_taggedPairScore_eq B source.tags source.verified 0x44b Erdos23Certificate90H8Core.autos10 auto separate _).symm

def rawGroup11 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group11.group.evaluate B (degreePrunedRootSource B 6 0xc)

def semanticRows11 : List (ℕ × PairScoredRow 25 6 90 90 0xc) := [
    (50446195324442628480000000000000, PairScoredRow.ofLower 0xc),
    (188085079964445048000000000000000, PairScoredRow.ofCut 0xc 0x0 0x153f153e153e1428 0x0)
  ]

theorem rowsOK11 : semanticRows11.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data11 := by
  simp only [semanticRows11, Erdos23Certificate90H8Core.data11, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup11 (B : AdjMatrix 8) : rawGroup11 B = Erdos23Certificate90H8Core.g11 B := by
  change (EvaluatedRootGroup.prunedPair 0xc semanticRows11).evaluate B
    (degreePrunedRootSource B 6 0xc) = _
  exact core_pairScore 0xc semanticRows11 B _ _ rowsOK11

theorem tagGroup11 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup11 B = Erdos23Certificate90H8Core.tg11 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xc (by decide +kernel)
  have auto := checkedAutos 6 0xc Erdos23Certificate90H8Core.autos11 Erdos23Certificate90H8Core.autOK11
  rw [coreGroup11 B]
  unfold Erdos23Certificate90H8Core.tg11 Erdos23Certificate90H8Core.g11
  exact (core_taggedPairScore_eq B source.tags source.verified 0xc Erdos23Certificate90H8Core.autos11 auto separate _).symm

def rawGroup12 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group12.group.evaluate B (degreePrunedRootSource B 6 0x4c)

def semanticRows12 : List (ℕ × PairScoredRow 25 6 90 90 0x4c) := [
    (269086327548975256320000000000000, PairScoredRow.ofUpper 0x4c),
    (5659156060942063680000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xe0004042f 0x0),
    (350515851297346627200000000000000, PairScoredRow.ofCut 0x4c 0x3f 0x100010117 0x0)
  ]

theorem rowsOK12 : semanticRows12.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data12 := by
  simp only [semanticRows12, Erdos23Certificate90H8Core.data12, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup12 (B : AdjMatrix 8) : rawGroup12 B = Erdos23Certificate90H8Core.g12 B := by
  change (EvaluatedRootGroup.prunedPair 0x4c semanticRows12).evaluate B
    (degreePrunedRootSource B 6 0x4c) = _
  exact core_pairScore 0x4c semanticRows12 B _ _ rowsOK12

theorem tagGroup12 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup12 B = Erdos23Certificate90H8Core.tg12 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4c (by decide +kernel)
  have auto := checkedAutos 6 0x4c Erdos23Certificate90H8Core.autos12 Erdos23Certificate90H8Core.autOK12
  rw [coreGroup12 B]
  unfold Erdos23Certificate90H8Core.tg12 Erdos23Certificate90H8Core.g12
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4c Erdos23Certificate90H8Core.autos12 auto separate _).symm

def rawGroup13 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group13.group.evaluate B (degreePrunedRootSource B 6 0x44c)

def semanticRows13 : List (ℕ × PairScoredRow 25 6 90 90 0x44c) := [
    (96312626695797240960000000000000, PairScoredRow.ofUpper 0x44c),
    (544279241819839680000000000000, PairScoredRow.ofCut 0x44c 0x1 0x1514141414141428 0x0),
    (101009235037768485120000000000000, PairScoredRow.ofCut 0x44c 0x3 0x1511111111111111 0x0),
    (3796622508261711744000, PairScoredRow.ofMoment 0x44c [(0x0, 20453), (0x1, 21195), (0x2, -5599), (0x3, -28433), (0x4, -5599), (0x5, -28433), (0x8, 18706), (0xa, 17098), (0xc, 17098), (0x10, 18706), (0x12, 17098), (0x14, 17098), (0x18, -30021), (0x1a, -15895), (0x1c, -15895), (0x20, 18706), (0x22, 17098), (0x24, 17098), (0x28, -30021), (0x2a, -15895), (0x2c, -15895), (0x30, -30021), (0x32, -15895), (0x34, -15895), (0x38, -9882), (0x3a, 12878), (0x3c, 12878)]),
    (5640479116034361984000, PairScoredRow.ofMoment 0x44c [(0x0, -10391), (0x1, -23869), (0x2, 10761), (0x3, 33059), (0x4, 10761), (0x5, 33059), (0x8, -33339), (0xa, 3438), (0xc, 3438), (0x10, -33339), (0x12, 3438), (0x14, 3438), (0x18, -13003), (0x1a, 4268), (0x1c, 4268), (0x20, -33339), (0x22, 3438), (0x24, 3438), (0x28, -13003), (0x2a, 4268), (0x2c, 4268), (0x30, -13003), (0x32, 4268), (0x34, 4268), (0x38, 52135), (0x3a, -9084), (0x3c, -9084)]),
    (11296774584406700928000, PairScoredRow.ofMoment 0x44c [(0x0, 908), (0x1, -192), (0x2, -5719), (0x3, -26820), (0x4, -5719), (0x5, -26820), (0x8, 11851), (0xa, 19058), (0xc, 19058), (0x10, 11851), (0x12, 19058), (0x14, 19058), (0x18, -30093), (0x1a, -5387), (0x1c, -5387), (0x20, 11851), (0x22, 19058), (0x24, 19058), (0x28, -30093), (0x2a, -5387), (0x2c, -5387), (0x30, -30093), (0x32, -5387), (0x34, -5387), (0x38, 18943), (0x3a, 36365), (0x3c, 36365)]),
    (14513995892795946624000, PairScoredRow.ofMoment 0x44c [(0x0, -10164), (0x1, -2333), (0x2, -5097), (0x3, -31851), (0x4, -5097), (0x5, -31851), (0x8, 6820), (0xa, 20315), (0xc, 20315), (0x10, 6820), (0x12, 20315), (0x14, 20315), (0x18, -9529), (0x1a, 3582), (0x1c, 3582), (0x20, 6820), (0x22, 20315), (0x24, 20315), (0x28, -9529), (0x2a, 3582), (0x2c, 3582), (0x30, -9529), (0x32, 3582), (0x34, 3582), (0x38, 21232), (0x3a, 46874), (0x3c, 46874)]),
    (10615844279408505984000, PairScoredRow.ofMoment 0x44c [(0x2, 17525), (0x3, 46952), (0x4, -17525), (0x5, -46952), (0xa, 22664), (0xc, -22664), (0x12, 22664), (0x14, -22664), (0x1a, 16979), (0x1c, -16979), (0x22, 22664), (0x24, -22664), (0x2a, 16979), (0x2c, -16979), (0x32, 16979), (0x34, -16979), (0x3a, 9087), (0x3c, -9087)]),
    (23637329555674665600000, PairScoredRow.ofMoment 0x44c [(0x2, 10020), (0x3, 40744), (0x4, -10020), (0x5, -40744), (0xa, 11845), (0xc, -11845), (0x12, 11845), (0x14, -11845), (0x1a, 27024), (0x1c, -27024), (0x22, 11845), (0x24, -11845), (0x2a, 27024), (0x2c, -27024), (0x32, 27024), (0x34, -27024), (0x3a, 25054), (0x3c, -25054)]),
    (754894958278640256000, PairScoredRow.ofMoment 0x44c [(0x0, -2036), (0x1, 15723), (0x2, 6958), (0x3, 11120), (0x4, 6958), (0x5, 11120), (0x8, 11015), (0xa, -18317), (0xc, -18317), (0x10, 11015), (0x12, -18317), (0x14, -18317), (0x18, 20652), (0x1a, -4615), (0x1c, -4615), (0x20, 11015), (0x22, -18317), (0x24, -18317), (0x28, 20652), (0x2a, -4615), (0x2c, -4615), (0x30, 20652), (0x32, -4615), (0x34, -4615), (0x38, -71078), (0x3a, -16854), (0x3c, -16854)]),
    (818909618321063808000, PairScoredRow.ofMoment 0x44c [(0x0, -2885), (0x1, 35205), (0x2, -34312), (0x3, -24261), (0x4, -34312), (0x5, -24261), (0x8, 19080), (0xa, 3755), (0xc, 3755), (0x10, 19080), (0x12, 3755), (0x14, 3755), (0x18, -4886), (0x1a, -3611), (0x1c, -3611), (0x20, 19080), (0x22, 3755), (0x24, 3755), (0x28, -4886), (0x2a, -3611), (0x2c, -3611), (0x30, -4886), (0x32, -3611), (0x34, -3611), (0x38, -32429), (0x3a, 37697), (0x3c, 37697)])
  ]

theorem rowsOK13 : semanticRows13.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data13 := by
  simp only [semanticRows13, Erdos23Certificate90H8Core.data13, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup13 (B : AdjMatrix 8) : rawGroup13 B = Erdos23Certificate90H8Core.g13 B := by
  change (EvaluatedRootGroup.prunedPair 0x44c semanticRows13).evaluate B
    (degreePrunedRootSource B 6 0x44c) = _
  exact core_pairScore 0x44c semanticRows13 B _ _ rowsOK13

theorem tagGroup13 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup13 B = Erdos23Certificate90H8Core.tg13 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x44c (by decide +kernel)
  have auto := checkedAutos 6 0x44c Erdos23Certificate90H8Core.autos13 Erdos23Certificate90H8Core.autOK13
  rw [coreGroup13 B]
  unfold Erdos23Certificate90H8Core.tg13 Erdos23Certificate90H8Core.g13
  exact (core_taggedPairScore_eq B source.tags source.verified 0x44c Erdos23Certificate90H8Core.autos13 auto separate _).symm

def rawGroup14 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group14.group.evaluate B (degreePrunedRootSource B 6 0xd)

def semanticRows14 : List (ℕ × PairScoredRow 25 6 90 90 0xd) := [
    (154329035366239493760000000000000, PairScoredRow.ofUpper 0xd),
    (9492980504926343040000000000000, PairScoredRow.ofCut 0xd 0xc 0x537042704270006 0x0),
    (11901986235943816320000000000000, PairScoredRow.ofCut 0xd 0xc 0x426042604260426 0x0)
  ]

theorem rowsOK14 : semanticRows14.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data14 := by
  simp only [semanticRows14, Erdos23Certificate90H8Core.data14, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup14 (B : AdjMatrix 8) : rawGroup14 B = Erdos23Certificate90H8Core.g14 B := by
  change (EvaluatedRootGroup.prunedPair 0xd semanticRows14).evaluate B
    (degreePrunedRootSource B 6 0xd) = _
  exact core_pairScore 0xd semanticRows14 B _ _ rowsOK14

theorem tagGroup14 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup14 B = Erdos23Certificate90H8Core.tg14 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xd (by decide +kernel)
  have auto := checkedAutos 6 0xd Erdos23Certificate90H8Core.autos14 Erdos23Certificate90H8Core.autOK14
  rw [coreGroup14 B]
  unfold Erdos23Certificate90H8Core.tg14 Erdos23Certificate90H8Core.g14
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd Erdos23Certificate90H8Core.autos14 auto separate _).symm

def rawGroup15 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group15.group.evaluate B (degreePrunedRootSource B 6 0x44d)

def semanticRows15 : List (ℕ × PairScoredRow 25 6 90 90 0x44d) := [
    (68843453920178192640000000000000, PairScoredRow.ofLower 0x44d)
  ]

theorem rowsOK15 : semanticRows15.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data15 := by
  simp only [semanticRows15, Erdos23Certificate90H8Core.data15, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup15 (B : AdjMatrix 8) : rawGroup15 B = Erdos23Certificate90H8Core.g15 B := by
  change (EvaluatedRootGroup.prunedPair 0x44d semanticRows15).evaluate B
    (degreePrunedRootSource B 6 0x44d) = _
  exact core_pairScore 0x44d semanticRows15 B _ _ rowsOK15

theorem tagGroup15 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup15 B = Erdos23Certificate90H8Core.tg15 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x44d (by decide +kernel)
  have auto := checkedAutos 6 0x44d Erdos23Certificate90H8Core.autos15 Erdos23Certificate90H8Core.autOK15
  rw [coreGroup15 B]
  unfold Erdos23Certificate90H8Core.tg15 Erdos23Certificate90H8Core.g15
  exact (core_taggedPairScore_eq B source.tags source.verified 0x44d Erdos23Certificate90H8Core.autos15 auto separate _).symm

def rawGroup16 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group16.group.evaluate B (degreePrunedRootSource B 6 0x56)

def semanticRows16 : List (ℕ × PairScoredRow 25 6 90 90 0x56) := [
    (520598570308893457920000000000000, PairScoredRow.ofUpper 0x56),
    (111346930821603818880000000000000, PairScoredRow.ofCut 0x56 0x2d 0x105010501050105 0x0)
  ]

theorem rowsOK16 : semanticRows16.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data16 := by
  simp only [semanticRows16, Erdos23Certificate90H8Core.data16, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup16 (B : AdjMatrix 8) : rawGroup16 B = Erdos23Certificate90H8Core.g16 B := by
  change (EvaluatedRootGroup.prunedPair 0x56 semanticRows16).evaluate B
    (degreePrunedRootSource B 6 0x56) = _
  exact core_pairScore 0x56 semanticRows16 B _ _ rowsOK16

theorem tagGroup16 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup16 B = Erdos23Certificate90H8Core.tg16 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x56 (by decide +kernel)
  have auto := checkedAutos 6 0x56 Erdos23Certificate90H8Core.autos16 Erdos23Certificate90H8Core.autOK16
  rw [coreGroup16 B]
  unfold Erdos23Certificate90H8Core.tg16 Erdos23Certificate90H8Core.g16
  exact (core_taggedPairScore_eq B source.tags source.verified 0x56 Erdos23Certificate90H8Core.autos16 auto separate _).symm

def rawGroup17 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group17.group.evaluate B (degreePrunedRootSource B 6 0x1e)

def semanticRows17 : List (ℕ × PairScoredRow 25 6 90 90 0x1e) := [
    (11320821380570375520000000000000, PairScoredRow.ofLower 0x1e),
    (47447106213770147808000, PairScoredRow.ofMoment 0x1e [(0x10, 27579), (0x11, 29362), (0x12, 29362), (0x13, 19885), (0x14, 29362), (0x18, 29362), (0x1c, 19885), (0x20, -27579), (0x21, -29362), (0x22, -29362), (0x23, -19885), (0x24, -29362), (0x28, -29362), (0x2c, -19885)])
  ]

theorem rowsOK17 : semanticRows17.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data17 := by
  simp only [semanticRows17, Erdos23Certificate90H8Core.data17, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup17 (B : AdjMatrix 8) : rawGroup17 B = Erdos23Certificate90H8Core.g17 B := by
  change (EvaluatedRootGroup.prunedPair 0x1e semanticRows17).evaluate B
    (degreePrunedRootSource B 6 0x1e) = _
  exact core_pairScore 0x1e semanticRows17 B _ _ rowsOK17

theorem tagGroup17 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup17 B = Erdos23Certificate90H8Core.tg17 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x1e (by decide +kernel)
  have auto := checkedAutos 6 0x1e Erdos23Certificate90H8Core.autos17 Erdos23Certificate90H8Core.autOK17
  rw [coreGroup17 B]
  unfold Erdos23Certificate90H8Core.tg17 Erdos23Certificate90H8Core.g17
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1e Erdos23Certificate90H8Core.autos17 auto separate _).symm

def rawGroup18 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group18.group.evaluate B (degreePrunedRootSource B 6 0x5e)

def semanticRows18 : List (ℕ × PairScoredRow 25 6 90 90 0x5e) := [
    (57141132283791198720000000000000, PairScoredRow.ofLower 0x5e),
    (114952691531660209920000000000000, PairScoredRow.ofCut 0x5e 0x33 0x111110001115 0x0)
  ]

theorem rowsOK18 : semanticRows18.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data18 := by
  simp only [semanticRows18, Erdos23Certificate90H8Core.data18, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup18 (B : AdjMatrix 8) : rawGroup18 B = Erdos23Certificate90H8Core.g18 B := by
  change (EvaluatedRootGroup.prunedPair 0x5e semanticRows18).evaluate B
    (degreePrunedRootSource B 6 0x5e) = _
  exact core_pairScore 0x5e semanticRows18 B _ _ rowsOK18

theorem tagGroup18 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup18 B = Erdos23Certificate90H8Core.tg18 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x5e (by decide +kernel)
  have auto := checkedAutos 6 0x5e Erdos23Certificate90H8Core.autos18 Erdos23Certificate90H8Core.autOK18
  rw [coreGroup18 B]
  unfold Erdos23Certificate90H8Core.tg18 Erdos23Certificate90H8Core.g18
  exact (core_taggedPairScore_eq B source.tags source.verified 0x5e Erdos23Certificate90H8Core.autos18 auto separate _).symm

def rawGroup19 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group19.group.evaluate B (degreePrunedRootSource B 6 0x454)

def semanticRows19 : List (ℕ × PairScoredRow 25 6 90 90 0x454) := [
    (175038548938969161600000000000000, PairScoredRow.ofUpper 0x454),
    (154675885352010533280000000000000, PairScoredRow.ofCut 0x454 0x0 0x1115111411143228 0x0),
    (8091835851567815424000, PairScoredRow.ofMoment 0x454 [(0x0, -43073), (0x1, -4233), (0x2, -4233), (0x3, 26015), (0x4, 14736), (0x5, 12469), (0x8, 14736), (0x9, 12469), (0xc, 13446), (0xd, -8011), (0x10, 14736), (0x12, 12469), (0x14, -26574), (0x18, -26574), (0x1c, -9048), (0x20, 14736), (0x22, 12469), (0x24, -26574), (0x28, -26574), (0x2c, -9048), (0x30, 13446), (0x32, -8011), (0x34, -9048), (0x38, -9048), (0x3c, 47952)]),
    (26615256136308766080000, PairScoredRow.ofMoment 0x454 [(0x4, -951), (0x5, -26194), (0x8, 951), (0x9, 26194), (0x10, 301), (0x12, 8293), (0x14, -29775), (0x18, 57360), (0x1c, 2478), (0x20, -301), (0x22, -8293), (0x24, -57360), (0x28, 29775), (0x2c, -2478), (0x34, -7828), (0x38, 7828)]),
    (1309883584416777216000, PairScoredRow.ofMoment 0x454 [(0x0, 9364), (0x1, 13362), (0x2, 13362), (0x3, 46735), (0x4, 1899), (0x5, 7308), (0x8, 1899), (0x9, 7308), (0xc, -9041), (0xd, -24507), (0x10, 1899), (0x12, 7308), (0x14, -10664), (0x18, -10664), (0x1c, -33267), (0x20, 1899), (0x22, 7308), (0x24, -10664), (0x28, -10664), (0x2c, -33267), (0x30, -9041), (0x32, -24507), (0x34, -33267), (0x38, -33267), (0x3c, -29947)]),
    (1616677288180504704000, PairScoredRow.ofMoment 0x454 [(0x0, 48465), (0x1, 13378), (0x2, 13378), (0x3, -23546), (0x4, -29661), (0x5, -1013), (0x8, -29661), (0x9, -1013), (0xc, -23160), (0xd, 1561), (0x10, -29661), (0x12, -1013), (0x14, 13091), (0x18, 13091), (0x1c, 11814), (0x20, -29661), (0x22, -1013), (0x24, 13091), (0x28, 13091), (0x2c, 11814), (0x30, -23160), (0x32, 1561), (0x34, 11814), (0x38, 11814), (0x3c, -29903)]),
    (4405403566154739456000, PairScoredRow.ofMoment 0x454 [(0x0, 43843), (0x1, -1404), (0x2, -1404), (0x3, -21690), (0x4, -27952), (0x5, -5605), (0x8, -27952), (0x9, -5605), (0xc, -15677), (0xd, 269), (0x10, -27952), (0x12, -5605), (0x14, 18639), (0x18, 18639), (0x1c, 20854), (0x20, -27952), (0x22, -5605), (0x24, 18639), (0x28, 18639), (0x2c, 20854), (0x30, -15677), (0x32, 269), (0x34, 20854), (0x38, 20854), (0x3c, -27048)]),
    (48991342251184724160000, PairScoredRow.ofMoment 0x454 [(0x0, 13837), (0x1, 14485), (0x2, 14485), (0x3, 49375), (0x4, -5760), (0x5, 10330), (0x8, -5760), (0x9, 10330), (0xc, -12823), (0xd, -30120), (0x10, -5760), (0x12, 10330), (0x14, -18953), (0x18, -18953), (0x1c, -26293), (0x20, -5760), (0x22, 10330), (0x24, -18953), (0x28, -18953), (0x2c, -26293), (0x30, -12823), (0x32, -30120), (0x34, -26293), (0x38, -26293), (0x3c, -6780)])
  ]

theorem rowsOK19 : semanticRows19.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data19 := by
  simp only [semanticRows19, Erdos23Certificate90H8Core.data19, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup19 (B : AdjMatrix 8) : rawGroup19 B = Erdos23Certificate90H8Core.g19 B := by
  change (EvaluatedRootGroup.prunedPair 0x454 semanticRows19).evaluate B
    (degreePrunedRootSource B 6 0x454) = _
  exact core_pairScore 0x454 semanticRows19 B _ _ rowsOK19

theorem tagGroup19 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup19 B = Erdos23Certificate90H8Core.tg19 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x454 (by decide +kernel)
  have auto := checkedAutos 6 0x454 Erdos23Certificate90H8Core.autos19 Erdos23Certificate90H8Core.autOK19
  rw [coreGroup19 B]
  unfold Erdos23Certificate90H8Core.tg19 Erdos23Certificate90H8Core.g19
  exact (core_taggedPairScore_eq B source.tags source.verified 0x454 Erdos23Certificate90H8Core.autos19 auto separate _).symm

def rawGroup20 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group20.group.evaluate B (degreePrunedRootSource B 6 0x456)

def semanticRows20 : List (ℕ × PairScoredRow 25 6 90 90 0x456) := [
    (282083172317657948160000000000000, PairScoredRow.ofLower 0x456)
  ]

theorem rowsOK20 : semanticRows20.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data20 := by
  simp only [semanticRows20, Erdos23Certificate90H8Core.data20, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup20 (B : AdjMatrix 8) : rawGroup20 B = Erdos23Certificate90H8Core.g20 B := by
  change (EvaluatedRootGroup.prunedPair 0x456 semanticRows20).evaluate B
    (degreePrunedRootSource B 6 0x456) = _
  exact core_pairScore 0x456 semanticRows20 B _ _ rowsOK20

theorem tagGroup20 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup20 B = Erdos23Certificate90H8Core.tg20 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x456 (by decide +kernel)
  have auto := checkedAutos 6 0x456 Erdos23Certificate90H8Core.autos20 Erdos23Certificate90H8Core.autOK20
  rw [coreGroup20 B]
  unfold Erdos23Certificate90H8Core.tg20 Erdos23Certificate90H8Core.g20
  exact (core_taggedPairScore_eq B source.tags source.verified 0x456 Erdos23Certificate90H8Core.autos20 auto separate _).symm

def rawGroup21 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group21.group.evaluate B (degreePrunedRootSource B 6 0x455)

def semanticRows21 : List (ℕ × PairScoredRow 25 6 90 90 0x455) := [
    (248719804692809123520000000000000, PairScoredRow.ofLower 0x455),
    (83432719251504675360000000000000, PairScoredRow.ofCut 0x455 0x3e 0x1000100010223 0x0)
  ]

theorem rowsOK21 : semanticRows21.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data21 := by
  simp only [semanticRows21, Erdos23Certificate90H8Core.data21, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup21 (B : AdjMatrix 8) : rawGroup21 B = Erdos23Certificate90H8Core.g21 B := by
  change (EvaluatedRootGroup.prunedPair 0x455 semanticRows21).evaluate B
    (degreePrunedRootSource B 6 0x455) = _
  exact core_pairScore 0x455 semanticRows21 B _ _ rowsOK21

theorem tagGroup21 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup21 B = Erdos23Certificate90H8Core.tg21 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x455 (by decide +kernel)
  have auto := checkedAutos 6 0x455 Erdos23Certificate90H8Core.autos21 Erdos23Certificate90H8Core.autOK21
  rw [coreGroup21 B]
  unfold Erdos23Certificate90H8Core.tg21 Erdos23Certificate90H8Core.g21
  exact (core_taggedPairScore_eq B source.tags source.verified 0x455 Erdos23Certificate90H8Core.autos21 auto separate _).symm

def rawGroup22 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group22.group.evaluate B (degreePrunedRootSource B 6 0x45e)

def semanticRows22 : List (ℕ × PairScoredRow 25 6 90 90 0x45e) := [
    (48343113716763761280000000000000, PairScoredRow.ofLower 0x45e),
    (64058879675256681600000000000000, PairScoredRow.ofCut 0x45e 0x1c 0x11511150000000a 0x0),
    (32436996274773699840000000000000, PairScoredRow.ofCut 0x45e 0x3c 0x40004001f 0x0)
  ]

theorem rowsOK22 : semanticRows22.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data22 := by
  simp only [semanticRows22, Erdos23Certificate90H8Core.data22, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup22 (B : AdjMatrix 8) : rawGroup22 B = Erdos23Certificate90H8Core.g22 B := by
  change (EvaluatedRootGroup.prunedPair 0x45e semanticRows22).evaluate B
    (degreePrunedRootSource B 6 0x45e) = _
  exact core_pairScore 0x45e semanticRows22 B _ _ rowsOK22

theorem tagGroup22 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup22 B = Erdos23Certificate90H8Core.tg22 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x45e (by decide +kernel)
  have auto := checkedAutos 6 0x45e Erdos23Certificate90H8Core.autos22 Erdos23Certificate90H8Core.autOK22
  rw [coreGroup22 B]
  unfold Erdos23Certificate90H8Core.tg22 Erdos23Certificate90H8Core.g22
  exact (core_taggedPairScore_eq B source.tags source.verified 0x45e Erdos23Certificate90H8Core.autos22 auto separate _).symm

def rawGroup23 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group23.group.evaluate B (degreePrunedRootSource B 6 0x4a0)

def semanticRows23 : List (ℕ × PairScoredRow 25 6 90 90 0x4a0) := [
    (48573569317158658080000000000000, PairScoredRow.ofLower 0x4a0),
    (12228373999133572896000, PairScoredRow.ofMoment 0x4a0 [(0x7, -35355), (0xb, 35355), (0x15, 35355), (0x19, -35355), (0x26, 35355), (0x2a, -35355), (0x34, -35355), (0x38, 35355)]),
    (25755554529295224480000000000000, PairScoredRow.ofCut 0x4a0 0x14 0x100054502000f8e 0x0),
    (599759140658255424000, PairScoredRow.ofMoment 0x4a0 [(0x0, -24815), (0x1, -10088), (0x2, -10088), (0x3, -14290), (0x4, -10088), (0x5, -14290), (0x6, -14290), (0x7, 28114), (0x8, -10088), (0x9, -14290), (0xa, -14290), (0xb, 28114), (0x10, -10088), (0x11, -14290), (0x14, -14290), (0x15, 28114), (0x18, -14290), (0x19, 28114), (0x20, -10088), (0x22, -14290), (0x24, -14290), (0x26, 28114), (0x28, -14290), (0x2a, 28114), (0x30, -14290), (0x34, 28114), (0x38, 28114)])
  ]

theorem rowsOK23 : semanticRows23.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data23 := by
  simp only [semanticRows23, Erdos23Certificate90H8Core.data23, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup23 (B : AdjMatrix 8) : rawGroup23 B = Erdos23Certificate90H8Core.g23 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a0 semanticRows23).evaluate B
    (degreePrunedRootSource B 6 0x4a0) = _
  exact core_pairScore 0x4a0 semanticRows23 B _ _ rowsOK23

theorem tagGroup23 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup23 B = Erdos23Certificate90H8Core.tg23 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4a0 (by decide +kernel)
  have auto := checkedAutos 6 0x4a0 Erdos23Certificate90H8Core.autos23 Erdos23Certificate90H8Core.autOK23
  rw [coreGroup23 B]
  unfold Erdos23Certificate90H8Core.tg23 Erdos23Certificate90H8Core.g23
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a0 Erdos23Certificate90H8Core.autos23 auto separate _).symm

def rawGroup24 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group24.group.evaluate B (degreePrunedRootSource B 6 0xde)

def semanticRows24 : List (ℕ × PairScoredRow 25 6 90 90 0xde) := [
    (119605688664183912960000000000000, PairScoredRow.ofUpper 0xde),
    (69527899471770210240000000000000, PairScoredRow.ofCut 0xde 0xc 0x1111000f0111000c 0x0),
    (1199258045637886080000, PairScoredRow.ofMoment 0xde [(0x0, -33852), (0x1, -6938), (0x2, -6938), (0x3, 43511), (0x4, -591), (0x8, -591), (0xc, -83), (0x10, -591), (0x14, -83), (0x18, -83), (0x1c, 33761), (0x20, -56486), (0x21, -13981), (0x22, -13981), (0x23, 41029), (0x24, 3051), (0x28, 3051), (0x2c, 7938), (0x30, 3051), (0x34, 7938), (0x38, 7938), (0x3c, 15547)]),
    (38066334712028884800000000000000, PairScoredRow.ofCut 0xde 0x1c 0x111111f0000000c 0x0),
    (21294457885776886272000, PairScoredRow.ofMoment 0xde [(0x0, -25), (0x1, -11380), (0x2, -11380), (0x3, 31322), (0x4, 26385), (0x8, 26385), (0xc, -7606), (0x10, 26385), (0x14, -7606), (0x18, -7606), (0x1c, 7529), (0x20, -62281), (0x21, -18756), (0x22, -18756), (0x23, -14556), (0x24, -18034), (0x28, -18034), (0x2c, -5768), (0x30, -18034), (0x34, -5768), (0x38, -5768), (0x3c, 23904)]),
    (80976881843028864000, PairScoredRow.ofMoment 0xde [(0x0, 33371), (0x1, 15674), (0x2, 15674), (0x3, -9553), (0x4, -9995), (0x8, -9995), (0xc, 11220), (0x10, -9995), (0x14, 11220), (0x18, 11220), (0x1c, -68385), (0x20, 27656), (0x21, 4081), (0x22, 4081), (0x23, -21346), (0x24, -14738), (0x28, -14738), (0x2c, -5170), (0x30, -14738), (0x34, -5170), (0x38, -5170), (0x3c, -31053)]),
    (9504536473585448064000, PairScoredRow.ofMoment 0xde [(0x0, -397), (0x1, 12520), (0x2, 12520), (0x3, -33697), (0x4, -25386), (0x8, -25386), (0xc, 17511), (0x10, -25386), (0x14, 17511), (0x18, 17511), (0x1c, 4107), (0x20, 56903), (0x21, -4211), (0x22, -4211), (0x23, 22150), (0x24, 16204), (0x28, 16204), (0x2c, 8110), (0x30, 16204), (0x34, 8110), (0x38, 8110), (0x3c, -30523)]),
    (5240506514339238912000, PairScoredRow.ofMoment 0xde [(0x0, -5160), (0x1, -1936), (0x2, -1936), (0x3, -25835), (0x4, -26831), (0x8, -26831), (0xc, 12619), (0x10, -26831), (0x14, 12619), (0x18, 12619), (0x1c, -1156), (0x20, 54257), (0x21, 7114), (0x22, 7114), (0x23, 43226), (0x24, 20778), (0x28, 20778), (0x2c, 12037), (0x30, 20778), (0x34, 12037), (0x38, 12037), (0x3c, -4051)]),
    (36190305118963505664000, PairScoredRow.ofMoment 0xde [(0x0, -22000), (0x1, -17569), (0x2, -17569), (0x3, 21064), (0x4, 22012), (0x8, 22012), (0xc, -8757), (0x10, 22012), (0x14, -8757), (0x18, -8757), (0x1c, 36925), (0x20, -33446), (0x21, -11034), (0x22, -11034), (0x23, -14643), (0x24, -8509), (0x28, -8509), (0x2c, 7695), (0x30, -8509), (0x34, 7695), (0x38, 7695), (0x3c, 58621)]),
    (7161150857733556992000, PairScoredRow.ofMoment 0xde [(0x0, -19219), (0x1, -9293), (0x2, -9293), (0x3, -21891), (0x4, -23700), (0x8, -23700), (0xc, 10838), (0x10, -23700), (0x14, 10838), (0x18, 10838), (0x1c, 25838), (0x20, 39786), (0x21, 17339), (0x22, 17339), (0x23, 40420), (0x24, 21353), (0x28, 21353), (0x2c, 17233), (0x30, 21353), (0x34, 17233), (0x38, 17233), (0x3c, 14030)])
  ]

theorem rowsOK24 : semanticRows24.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data24 := by
  simp only [semanticRows24, Erdos23Certificate90H8Core.data24, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup24 (B : AdjMatrix 8) : rawGroup24 B = Erdos23Certificate90H8Core.g24 B := by
  change (EvaluatedRootGroup.prunedPair 0xde semanticRows24).evaluate B
    (degreePrunedRootSource B 6 0xde) = _
  exact core_pairScore 0xde semanticRows24 B _ _ rowsOK24

theorem tagGroup24 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup24 B = Erdos23Certificate90H8Core.tg24 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xde (by decide +kernel)
  have auto := checkedAutos 6 0xde Erdos23Certificate90H8Core.autos24 Erdos23Certificate90H8Core.autOK24
  rw [coreGroup24 B]
  unfold Erdos23Certificate90H8Core.tg24 Erdos23Certificate90H8Core.g24
  exact (core_taggedPairScore_eq B source.tags source.verified 0xde Erdos23Certificate90H8Core.autos24 auto separate _).symm

def rawGroup25 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group25.group.evaluate B (degreePrunedRootSource B 6 0x4de)

def semanticRows25 : List (ℕ × PairScoredRow 25 6 90 90 0x4de) := [
    (224100963913754188800000000000000, PairScoredRow.ofLower 0x4de),
    (11078205902799235200000000000000, PairScoredRow.ofCut 0x4de 0x23 0x1000000011111115 0x0)
  ]

theorem rowsOK25 : semanticRows25.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data25 := by
  simp only [semanticRows25, Erdos23Certificate90H8Core.data25, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup25 (B : AdjMatrix 8) : rawGroup25 B = Erdos23Certificate90H8Core.g25 B := by
  change (EvaluatedRootGroup.prunedPair 0x4de semanticRows25).evaluate B
    (degreePrunedRootSource B 6 0x4de) = _
  exact core_pairScore 0x4de semanticRows25 B _ _ rowsOK25

theorem tagGroup25 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup25 B = Erdos23Certificate90H8Core.tg25 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4de (by decide +kernel)
  have auto := checkedAutos 6 0x4de Erdos23Certificate90H8Core.autos25 Erdos23Certificate90H8Core.autOK25
  rw [coreGroup25 B]
  unfold Erdos23Certificate90H8Core.tg25 Erdos23Certificate90H8Core.g25
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4de Erdos23Certificate90H8Core.autos25 auto separate _).symm

def rawGroup26 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group26.group.evaluate B (degreePrunedRootSource B 6 0x4ac)

def semanticRows26 : List (ℕ × PairScoredRow 25 6 90 90 0x4ac) := [
    (397926049047812651520000000000000, PairScoredRow.ofUpper 0x4ac),
    (155062971520925973120000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x111051101310110 0x0),
    (16056262090397612160000000000000, PairScoredRow.ofCut 0x4ac 0x3 0x111051001310510 0x0),
    (60101587964687068800000000000000, PairScoredRow.ofCut 0x4ac 0x3c 0x100050003000f 0x0),
    (34331119732205936640000000000000, PairScoredRow.ofCut 0x4ac 0x27 0x101010101030103 0x0)
  ]

theorem rowsOK26 : semanticRows26.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data26 := by
  simp only [semanticRows26, Erdos23Certificate90H8Core.data26, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup26 (B : AdjMatrix 8) : rawGroup26 B = Erdos23Certificate90H8Core.g26 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ac semanticRows26).evaluate B
    (degreePrunedRootSource B 6 0x4ac) = _
  exact core_pairScore 0x4ac semanticRows26 B _ _ rowsOK26

theorem tagGroup26 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup26 B = Erdos23Certificate90H8Core.tg26 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4ac (by decide +kernel)
  have auto := checkedAutos 6 0x4ac Erdos23Certificate90H8Core.autos26 Erdos23Certificate90H8Core.autOK26
  rw [coreGroup26 B]
  unfold Erdos23Certificate90H8Core.tg26 Erdos23Certificate90H8Core.g26
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ac Erdos23Certificate90H8Core.autos26 auto separate _).symm

def rawGroup27 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group27.group.evaluate B (degreePrunedRootSource B 6 0xec)

def semanticRows27 : List (ℕ × PairScoredRow 25 6 90 90 0xec) := [
    (8630652480057425664000000000000, PairScoredRow.ofLower 0xec)
  ]

theorem rowsOK27 : semanticRows27.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data27 := by
  simp only [semanticRows27, Erdos23Certificate90H8Core.data27, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup27 (B : AdjMatrix 8) : rawGroup27 B = Erdos23Certificate90H8Core.g27 B := by
  change (EvaluatedRootGroup.prunedPair 0xec semanticRows27).evaluate B
    (degreePrunedRootSource B 6 0xec) = _
  exact core_pairScore 0xec semanticRows27 B _ _ rowsOK27

theorem tagGroup27 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup27 B = Erdos23Certificate90H8Core.tg27 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xec (by decide +kernel)
  have auto := checkedAutos 6 0xec Erdos23Certificate90H8Core.autos27 Erdos23Certificate90H8Core.autOK27
  rw [coreGroup27 B]
  unfold Erdos23Certificate90H8Core.tg27 Erdos23Certificate90H8Core.g27
  exact (core_taggedPairScore_eq B source.tags source.verified 0xec Erdos23Certificate90H8Core.autos27 auto separate _).symm

def rawGroup28 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group28.group.evaluate B (degreePrunedRootSource B 6 0x4ec)

def semanticRows28 : List (ℕ × PairScoredRow 25 6 90 90 0x4ec) := [
    (16110438599576724480000000000000, PairScoredRow.ofUpper 0x4ec),
    (128149690034146556160000000000000, PairScoredRow.ofCut 0x4ec 0x34 0x10005000100052a 0x0),
    (386557258271655461760000000000000, PairScoredRow.ofCut 0x4ec 0x3c 0x100050001000f 0x0),
    (34348435084543789440000000000000, PairScoredRow.ofCut 0x4ec 0x18 0x11105150000002a 0x0)
  ]

theorem rowsOK28 : semanticRows28.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data28 := by
  simp only [semanticRows28, Erdos23Certificate90H8Core.data28, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup28 (B : AdjMatrix 8) : rawGroup28 B = Erdos23Certificate90H8Core.g28 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ec semanticRows28).evaluate B
    (degreePrunedRootSource B 6 0x4ec) = _
  exact core_pairScore 0x4ec semanticRows28 B _ _ rowsOK28

theorem tagGroup28 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup28 B = Erdos23Certificate90H8Core.tg28 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4ec (by decide +kernel)
  have auto := checkedAutos 6 0x4ec Erdos23Certificate90H8Core.autos28 Erdos23Certificate90H8Core.autOK28
  rw [coreGroup28 B]
  unfold Erdos23Certificate90H8Core.tg28 Erdos23Certificate90H8Core.g28
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ec Erdos23Certificate90H8Core.autos28 auto separate _).symm

def rawGroup29 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group29.group.evaluate B (degreePrunedRootSource B 6 0x4ad)

def semanticRows29 : List (ℕ × PairScoredRow 25 6 90 90 0x4ad) := [
    (15812262362707937280000000000000, PairScoredRow.ofLower 0x4ad),
    (126900636821436360960000000000000, PairScoredRow.ofCut 0x4ad 0x3 0x111051101310110 0x0),
    (56743231356678303360000000000000, PairScoredRow.ofCut 0x4ad 0x15 0x101051500000504 0x0),
    (25537033804523028480000000000000, PairScoredRow.ofCut 0x4ad 0xa 0x111051500220022 0x0)
  ]

theorem rowsOK29 : semanticRows29.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data29 := by
  simp only [semanticRows29, Erdos23Certificate90H8Core.data29, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup29 (B : AdjMatrix 8) : rawGroup29 B = Erdos23Certificate90H8Core.g29 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ad semanticRows29).evaluate B
    (degreePrunedRootSource B 6 0x4ad) = _
  exact core_pairScore 0x4ad semanticRows29 B _ _ rowsOK29

theorem tagGroup29 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup29 B = Erdos23Certificate90H8Core.tg29 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4ad (by decide +kernel)
  have auto := checkedAutos 6 0x4ad Erdos23Certificate90H8Core.autos29 Erdos23Certificate90H8Core.autOK29
  rw [coreGroup29 B]
  unfold Erdos23Certificate90H8Core.tg29 Erdos23Certificate90H8Core.g29
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ad Erdos23Certificate90H8Core.autos29 auto separate _).symm

def rawGroup30 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group30.group.evaluate B (degreePrunedRootSource B 6 0xce0)

def semanticRows30 : List (ℕ × PairScoredRow 25 6 90 90 0xce0) := [
    (86933839472136296640000000000000, PairScoredRow.ofLower 0xce0),
    (35841884272461523872000, PairScoredRow.ofMoment 0xce0 [(0x1, 24461), (0x2, 24461), (0x3, 31890), (0x5, 7369), (0x6, 7369), (0x7, 35841), (0x9, 7369), (0xa, 7369), (0xb, 35841), (0x10, -24461), (0x14, -7369), (0x18, -7369), (0x20, -24461), (0x24, -7369), (0x28, -7369), (0x30, -31890), (0x34, -35841), (0x38, -35841)]),
    (11478052031450403168000, PairScoredRow.ofMoment 0xce0 [(0x1, -11968), (0x2, -11968), (0x3, -18330), (0x5, 14241), (0x6, 14241), (0x7, 42227), (0x9, 14241), (0xa, 14241), (0xb, 42227), (0x10, 11968), (0x14, -14241), (0x18, -14241), (0x20, 11968), (0x24, -14241), (0x28, -14241), (0x30, 18330), (0x34, -42227), (0x38, -42227)]),
    (85451836472725459968000, PairScoredRow.ofMoment 0xce0 [(0x1, -3509), (0x2, 3509), (0x5, -2547), (0x6, 2547), (0x9, -2547), (0xa, 2547), (0x10, -49216), (0x14, -35724), (0x18, -35724), (0x20, 49216), (0x24, 35724), (0x28, 35724)]),
    (101995936978165100640000, PairScoredRow.ofMoment 0xce0 [(0x4, 17919), (0x5, 25570), (0x6, 25570), (0x7, 32122), (0x8, -17919), (0x9, -25570), (0xa, -25570), (0xb, -32122), (0x14, 25570), (0x18, -25570), (0x24, 25570), (0x28, -25570), (0x34, 32122), (0x38, -32122)]),
    (3475189027329842592000, PairScoredRow.ofMoment 0xce0 [(0x4, -48919), (0x5, -24052), (0x6, -24052), (0x7, 12101), (0x8, 48919), (0x9, 24052), (0xa, 24052), (0xb, -12101), (0x14, -24052), (0x18, 24052), (0x24, -24052), (0x28, 24052), (0x34, 12101), (0x38, -12101)]),
    (10693214797483665216000, PairScoredRow.ofMoment 0xce0 [(0x4, 44870), (0x5, 15220), (0x6, 15220), (0x7, 32094), (0x8, -44870), (0x9, -15220), (0xa, -15220), (0xb, -32094), (0x14, 15220), (0x18, -15220), (0x24, 15220), (0x28, -15220), (0x34, 32094), (0x38, -32094)]),
    (21520954485065740320000, PairScoredRow.ofMoment 0xce0 [(0x4, -33361), (0x5, -30618), (0x6, -30618), (0x7, -8280), (0x8, 33361), (0x9, 30618), (0xa, 30618), (0xb, 8280), (0x14, -30618), (0x18, 30618), (0x24, -30618), (0x28, 30618), (0x34, -8280), (0x38, 8280)]),
    (24999457241099480832000, PairScoredRow.ofMoment 0xce0 [(0x1, -10706), (0x2, -10706), (0x3, -19438), (0x5, -13460), (0x6, -13460), (0x7, -42827), (0x9, -13460), (0xa, -13460), (0xb, -42827), (0x10, 10706), (0x14, 13460), (0x18, 13460), (0x20, 10706), (0x24, 13460), (0x28, 13460), (0x30, 19438), (0x34, 42827), (0x38, 42827)]),
    (7675387254612288288000, PairScoredRow.ofMoment 0xce0 [(0x4, -67321), (0x5, -6826), (0x6, -6826), (0x7, 11865), (0x8, 67321), (0x9, 6826), (0xa, 6826), (0xb, -11865), (0x14, -6826), (0x18, 6826), (0x24, -6826), (0x28, 6826), (0x34, 11865), (0x38, -11865)]),
    (2043723711617546112000, PairScoredRow.ofMoment 0xce0 [(0x0, -6555), (0x1, 12499), (0x2, 12499), (0x3, -33072), (0x4, 54900), (0x5, -106), (0x6, -106), (0x7, -16707), (0x8, 54900), (0x9, -106), (0xa, -106), (0xb, -16707), (0x10, 12499), (0x14, -106), (0x18, -106), (0x20, 12499), (0x24, -106), (0x28, -106), (0x30, -33072), (0x34, -16707), (0x38, -16707)]),
    (34776011594010145536000, PairScoredRow.ofMoment 0xce0 [(0x1, 25303), (0x2, 25303), (0x3, 42168), (0x5, -12382), (0x6, -12382), (0x7, -25769), (0x9, -12382), (0xa, -12382), (0xb, -25769), (0x10, -25303), (0x14, 12382), (0x18, 12382), (0x20, -25303), (0x24, 12382), (0x28, 12382), (0x30, -42168), (0x34, 25769), (0x38, 25769)]),
    (310138731639652608000, PairScoredRow.ofMoment 0xce0 [(0x0, -12013), (0x1, -2037), (0x2, -2037), (0x3, -9678), (0x4, 52132), (0x5, 15020), (0x6, 15020), (0x7, -24554), (0x8, 52132), (0x9, 15020), (0xa, 15020), (0xb, -24554), (0x10, -2037), (0x14, 15020), (0x18, 15020), (0x20, -2037), (0x24, 15020), (0x28, 15020), (0x30, -9678), (0x34, -24554), (0x38, -24554)]),
    (9237065466983840640000000000000, PairScoredRow.ofCut 0xce0 0x3e 0x10001032b 0x0),
    (2142644248900552320000, PairScoredRow.ofMoment 0xce0 [(0x0, -23044), (0x1, 25459), (0x2, 25459), (0x3, -20842), (0x4, 41374), (0x5, 1459), (0x6, 1459), (0x7, -25333), (0x8, 41374), (0x9, 1459), (0xa, 1459), (0xb, -25333), (0x10, 25459), (0x14, 1459), (0x18, 1459), (0x20, 25459), (0x24, 1459), (0x28, 1459), (0x30, -20842), (0x34, -25333), (0x38, -25333)]),
    (3851153803717821216000, PairScoredRow.ofMoment 0xce0 [(0x0, 10337), (0x1, -34704), (0x2, -34704), (0x3, 6766), (0x4, 22191), (0x5, 20651), (0x6, 20651), (0x7, -12121), (0x8, 22191), (0x9, 20651), (0xa, 20651), (0xb, -12121), (0x10, -34704), (0x14, 20651), (0x18, 20651), (0x20, -34704), (0x24, 20651), (0x28, 20651), (0x30, 6766), (0x34, -12121), (0x38, -12121)]),
    (3597104228946760224000, PairScoredRow.ofMoment 0xce0 [(0x0, 13451), (0x1, 12391), (0x2, 12391), (0x3, -6708), (0x4, 41273), (0x5, 4357), (0x6, 4357), (0x7, -37270), (0x8, 41273), (0x9, 4357), (0xa, 4357), (0xb, -37270), (0x10, 12391), (0x14, 4357), (0x18, 4357), (0x20, 12391), (0x24, 4357), (0x28, 4357), (0x30, -6708), (0x34, -37270), (0x38, -37270)]),
    (271831723773492960000, PairScoredRow.ofMoment 0xce0 [(0x0, -27146), (0x1, 12955), (0x2, 12955), (0x3, -2948), (0x4, -34784), (0x5, -14532), (0x6, -14532), (0x7, 33410), (0x8, -34784), (0x9, -14532), (0xa, -14532), (0xb, 33410), (0x10, 12955), (0x14, -14532), (0x18, -14532), (0x20, 12955), (0x24, -14532), (0x28, -14532), (0x30, -2948), (0x34, 33410), (0x38, 33410)]),
    (582155352223275600000000000000, PairScoredRow.ofCut 0xce0 0x2 0x111011001100aba 0x0),
    (13478246220394571616000, PairScoredRow.ofMoment 0xce0 [(0x0, 2688), (0x1, 29798), (0x2, 29798), (0x3, -27644), (0x4, -29754), (0x5, -18969), (0x6, -18969), (0x7, 8119), (0x8, -29754), (0x9, -18969), (0xa, -18969), (0xb, 8119), (0x10, 29798), (0x14, -18969), (0x18, -18969), (0x20, 29798), (0x24, -18969), (0x28, -18969), (0x30, -27644), (0x34, 8119), (0x38, 8119)])
  ]

theorem rowsOK30 : semanticRows30.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data30 := by
  simp only [semanticRows30, Erdos23Certificate90H8Core.data30, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup30 (B : AdjMatrix 8) : rawGroup30 B = Erdos23Certificate90H8Core.g30 B := by
  change (EvaluatedRootGroup.prunedPair 0xce0 semanticRows30).evaluate B
    (degreePrunedRootSource B 6 0xce0) = _
  exact core_pairScore 0xce0 semanticRows30 B _ _ rowsOK30

theorem tagGroup30 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup30 B = Erdos23Certificate90H8Core.tg30 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xce0 (by decide +kernel)
  have auto := checkedAutos 6 0xce0 Erdos23Certificate90H8Core.autos30 Erdos23Certificate90H8Core.autOK30
  rw [coreGroup30 B]
  unfold Erdos23Certificate90H8Core.tg30 Erdos23Certificate90H8Core.g30
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce0 Erdos23Certificate90H8Core.autos30 auto separate _).symm

def rawGroup31 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group31.group.evaluate B (degreePrunedRootSource B 6 0xce2)

def semanticRows31 : List (ℕ × PairScoredRow 25 6 90 90 0xce2) := [
    (395814867377006246400000000000000, PairScoredRow.ofUpper 0xce2),
    (309792020874224676480000000000000, PairScoredRow.ofCut 0xce2 0x6 0x111010101010b02 0x0),
    (146913897141855486720000000000000, PairScoredRow.ofCut 0xce2 0x38 0x1000100a5a 0x0),
    (13845003552689379840000000000000, PairScoredRow.ofCut 0xce2 0x1 0x110011001100f50 0x0),
    (262350479401221657600000000000000, PairScoredRow.ofCut 0xce2 0x38 0x1000100010085e 0x0),
    (174176185696434472320000000000000, PairScoredRow.ofCut 0xce2 0x6 0x111010101010a0a 0x0),
    (62966779859669938560000000000000, PairScoredRow.ofCut 0xce2 0x38 0x10001000100a5a 0x0)
  ]

theorem rowsOK31 : semanticRows31.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data31 := by
  simp only [semanticRows31, Erdos23Certificate90H8Core.data31, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup31 (B : AdjMatrix 8) : rawGroup31 B = Erdos23Certificate90H8Core.g31 B := by
  change (EvaluatedRootGroup.prunedPair 0xce2 semanticRows31).evaluate B
    (degreePrunedRootSource B 6 0xce2) = _
  exact core_pairScore 0xce2 semanticRows31 B _ _ rowsOK31

theorem tagGroup31 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup31 B = Erdos23Certificate90H8Core.tg31 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xce2 (by decide +kernel)
  have auto := checkedAutos 6 0xce2 Erdos23Certificate90H8Core.autos31 Erdos23Certificate90H8Core.autOK31
  rw [coreGroup31 B]
  unfold Erdos23Certificate90H8Core.tg31 Erdos23Certificate90H8Core.g31
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce2 Erdos23Certificate90H8Core.autos31 auto separate _).symm

def rawGroup32 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group32.group.evaluate B (degreePrunedRootSource B 6 0xce6)

def semanticRows32 : List (ℕ × PairScoredRow 25 6 90 90 0xce6) := [
    (1049414419876235656320000000000000, PairScoredRow.ofUpper 0xce6),
    (447634375578224271360000000000000, PairScoredRow.ofCut 0xce6 0x6 0x111010101010b02 0x0),
    (192281969194482847680000000000000, PairScoredRow.ofCut 0xce6 0xb 0x111001100110011 0x0),
    (249105350088847042560000000000000, PairScoredRow.ofCut 0xce6 0x3c 0x100010001080f 0x0),
    (294338685221842060800000000000000, PairScoredRow.ofCut 0xce6 0x38 0x100010081e 0x0),
    (271812908581090873920000000000000, PairScoredRow.ofCut 0xce6 0x7 0x101010101010701 0x0),
    (7144196982378825600000000000000, PairScoredRow.ofCut 0xce6 0x3 0x110011001100f10 0x0)
  ]

theorem rowsOK32 : semanticRows32.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data32 := by
  simp only [semanticRows32, Erdos23Certificate90H8Core.data32, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup32 (B : AdjMatrix 8) : rawGroup32 B = Erdos23Certificate90H8Core.g32 B := by
  change (EvaluatedRootGroup.prunedPair 0xce6 semanticRows32).evaluate B
    (degreePrunedRootSource B 6 0xce6) = _
  exact core_pairScore 0xce6 semanticRows32 B _ _ rowsOK32

theorem tagGroup32 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup32 B = Erdos23Certificate90H8Core.tg32 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xce6 (by decide +kernel)
  have auto := checkedAutos 6 0xce6 Erdos23Certificate90H8Core.autos32 Erdos23Certificate90H8Core.autOK32
  rw [coreGroup32 B]
  unfold Erdos23Certificate90H8Core.tg32 Erdos23Certificate90H8Core.g32
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce6 Erdos23Certificate90H8Core.autos32 auto separate _).symm

def rawGroup33 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group33.group.evaluate B (degreePrunedRootSource B 6 0xcde)

def semanticRows33 : List (ℕ × PairScoredRow 25 6 90 90 0xcde) := [
    (30167609023171952640000000000000, PairScoredRow.ofLower 0xcde),
    (122513271378668478000000000000000, PairScoredRow.ofCut 0xcde 0x3c 0x10000000f 0x0),
    (3649819477339783440000000000000, PairScoredRow.ofCut 0xcde 0x3 0x1111111011111110 0x1),
    (3774086304986045664000, PairScoredRow.ofMoment 0xcde [(0x0, 17291), (0x1, -14733), (0x2, -14733), (0x3, -22412), (0x4, 89), (0x8, 89), (0xc, 13071), (0x10, 89), (0x14, 13071), (0x18, 13071), (0x1c, 20595), (0x20, 89), (0x24, 13071), (0x28, 13071), (0x2c, 20595), (0x30, 13071), (0x34, 20595), (0x38, 20595), (0x3c, -77735)]),
    (1320927327898760736000, PairScoredRow.ofMoment 0xcde [(0x0, 32421), (0x1, 1554), (0x2, 1554), (0x3, -19980), (0x4, -6253), (0x8, -6253), (0xc, 1718), (0x10, -6253), (0x14, 1718), (0x18, 1718), (0x1c, 24812), (0x20, -6253), (0x24, 1718), (0x28, 1718), (0x2c, 24812), (0x30, 1718), (0x34, 24812), (0x38, 24812), (0x3c, -76865)])
  ]

theorem rowsOK33 : semanticRows33.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data33 := by
  simp only [semanticRows33, Erdos23Certificate90H8Core.data33, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup33 (B : AdjMatrix 8) : rawGroup33 B = Erdos23Certificate90H8Core.g33 B := by
  change (EvaluatedRootGroup.prunedPair 0xcde semanticRows33).evaluate B
    (degreePrunedRootSource B 6 0xcde) = _
  exact core_pairScore 0xcde semanticRows33 B _ _ rowsOK33

theorem tagGroup33 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup33 B = Erdos23Certificate90H8Core.tg33 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xcde (by decide +kernel)
  have auto := checkedAutos 6 0xcde Erdos23Certificate90H8Core.autos33 Erdos23Certificate90H8Core.autOK33
  rw [coreGroup33 B]
  unfold Erdos23Certificate90H8Core.tg33 Erdos23Certificate90H8Core.g33
  exact (core_taggedPairScore_eq B source.tags source.verified 0xcde Erdos23Certificate90H8Core.autos33 auto separate _).symm

def rawGroup34 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group34.group.evaluate B (degreePrunedRootSource B 6 0xcec)

def semanticRows34 : List (ℕ × PairScoredRow 25 6 90 90 0xcec) := [
    (261003990646542528000000000000000, PairScoredRow.ofUpper 0xcec),
    (398392154854303800960000000000000, PairScoredRow.ofCut 0xcec 0x35 0x10001000515 0x0)
  ]

theorem rowsOK34 : semanticRows34.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data34 := by
  simp only [semanticRows34, Erdos23Certificate90H8Core.data34, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup34 (B : AdjMatrix 8) : rawGroup34 B = Erdos23Certificate90H8Core.g34 B := by
  change (EvaluatedRootGroup.prunedPair 0xcec semanticRows34).evaluate B
    (degreePrunedRootSource B 6 0xcec) = _
  exact core_pairScore 0xcec semanticRows34 B _ _ rowsOK34

theorem tagGroup34 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup34 B = Erdos23Certificate90H8Core.tg34 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xcec (by decide +kernel)
  have auto := checkedAutos 6 0xcec Erdos23Certificate90H8Core.autos34 Erdos23Certificate90H8Core.autOK34
  rw [coreGroup34 B]
  unfold Erdos23Certificate90H8Core.tg34 Erdos23Certificate90H8Core.g34
  exact (core_taggedPairScore_eq B source.tags source.verified 0xcec Erdos23Certificate90H8Core.autos34 auto separate _).symm

def rawGroup35 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group35.group.evaluate B (degreePrunedRootSource B 6 0xd78)

def semanticRows35 : List (ℕ × PairScoredRow 25 6 90 90 0xd78) := [
    (319294275364470954240000000000000, PairScoredRow.ofLower 0xd78),
    (10620482464417883904000, PairScoredRow.ofMoment 0xd78 [(0x1, -22769), (0x2, -12286), (0x3, 14844), (0x4, -12286), (0x5, 14844), (0x6, 23382), (0x7, -56500), (0x8, 22769), (0x10, 12286), (0x18, -14844), (0x20, 12286), (0x28, -14844), (0x30, -23382), (0x38, 56500)])
  ]

theorem rowsOK35 : semanticRows35.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data35 := by
  simp only [semanticRows35, Erdos23Certificate90H8Core.data35, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup35 (B : AdjMatrix 8) : rawGroup35 B = Erdos23Certificate90H8Core.g35 B := by
  change (EvaluatedRootGroup.prunedPair 0xd78 semanticRows35).evaluate B
    (degreePrunedRootSource B 6 0xd78) = _
  exact core_pairScore 0xd78 semanticRows35 B _ _ rowsOK35

theorem tagGroup35 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup35 B = Erdos23Certificate90H8Core.tg35 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xd78 (by decide +kernel)
  have auto := checkedAutos 6 0xd78 Erdos23Certificate90H8Core.autos35 Erdos23Certificate90H8Core.autOK35
  rw [coreGroup35 B]
  unfold Erdos23Certificate90H8Core.tg35 Erdos23Certificate90H8Core.g35
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd78 Erdos23Certificate90H8Core.autos35 auto separate _).symm

def rawGroup36 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group36.group.evaluate B (degreePrunedRootSource B 6 0xdf8)

def semanticRows36 : List (ℕ × PairScoredRow 25 6 90 90 0xdf8) := [
    (186618029400606767040000000000000, PairScoredRow.ofUpper 0xdf8),
    (342951478214254176960000000000000, PairScoredRow.ofCut 0xdf8 0x25 0x10000000101014c 0x0),
    (43073655801615220320000000000000, PairScoredRow.ofCut 0xdf8 0x7 0x101010101010101 0x0),
    (60461351094574473120000000000000, PairScoredRow.ofCut 0xdf8 0x2c 0x10100000101008e 0x0)
  ]

theorem rowsOK36 : semanticRows36.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data36 := by
  simp only [semanticRows36, Erdos23Certificate90H8Core.data36, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup36 (B : AdjMatrix 8) : rawGroup36 B = Erdos23Certificate90H8Core.g36 B := by
  change (EvaluatedRootGroup.prunedPair 0xdf8 semanticRows36).evaluate B
    (degreePrunedRootSource B 6 0xdf8) = _
  exact core_pairScore 0xdf8 semanticRows36 B _ _ rowsOK36

theorem tagGroup36 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup36 B = Erdos23Certificate90H8Core.tg36 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xdf8 (by decide +kernel)
  have auto := checkedAutos 6 0xdf8 Erdos23Certificate90H8Core.autos36 Erdos23Certificate90H8Core.autOK36
  rw [coreGroup36 B]
  unfold Erdos23Certificate90H8Core.tg36 Erdos23Certificate90H8Core.g36
  exact (core_taggedPairScore_eq B source.tags source.verified 0xdf8 Erdos23Certificate90H8Core.autos36 auto separate _).symm

def rawGroup37 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group37.group.evaluate B (degreePrunedRootSource B 6 0x1df8)

def semanticRows37 : List (ℕ × PairScoredRow 25 6 90 90 0x1df8) := [
    (193212944928268151040000000000000, PairScoredRow.ofUpper 0x1df8),
    (105758498681411194080000000000000, PairScoredRow.ofCut 0x1df8 0x38 0xfe 0x1),
    (157304148770065429440000000000000, PairScoredRow.ofCut 0x1df8 0xd 0x10100010001004c 0x1)
  ]

theorem rowsOK37 : semanticRows37.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data37 := by
  simp only [semanticRows37, Erdos23Certificate90H8Core.data37, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup37 (B : AdjMatrix 8) : rawGroup37 B = Erdos23Certificate90H8Core.g37 B := by
  change (EvaluatedRootGroup.prunedPair 0x1df8 semanticRows37).evaluate B
    (degreePrunedRootSource B 6 0x1df8) = _
  exact core_pairScore 0x1df8 semanticRows37 B _ _ rowsOK37

theorem tagGroup37 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup37 B = Erdos23Certificate90H8Core.tg37 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x1df8 (by decide +kernel)
  have auto := checkedAutos 6 0x1df8 Erdos23Certificate90H8Core.autos37 Erdos23Certificate90H8Core.autOK37
  rw [coreGroup37 B]
  unfold Erdos23Certificate90H8Core.tg37 Erdos23Certificate90H8Core.g37
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1df8 Erdos23Certificate90H8Core.autos37 auto separate _).symm

def rawGroup38 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group38.group.evaluate B (degreePrunedRootSource B 4 0x1e)

theorem coreGroup38 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup38 B = Erdos23Certificate90H8Core.g38 B := by
  have auto := checkedAutos 4 0x1e Erdos23Certificate90H8Core.autos38 Erdos23Certificate90H8Core.autOK38
  unfold rawGroup38 Erdos23Certificate90H8Group38.group Erdos23Certificate90H8Core.g38 Erdos23Certificate90H8Core.coefficient38
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup38 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup38 B = Erdos23Certificate90H8Core.tg38 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0x1e (by decide +kernel)
  have auto := checkedAutos 4 0x1e Erdos23Certificate90H8Core.autos38 Erdos23Certificate90H8Core.autOK38
  rw [coreGroup38 B symm]
  unfold Erdos23Certificate90H8Core.tg38 Erdos23Certificate90H8Core.g38
  trans fastOrbitBlock 25 B (matrix 4 0x1e) (listAveragedTwo (matrix 4 0x1e) Erdos23Certificate90H8Core.coefficient38)
  · exact core_orbitGram 25 B (matrix 4 0x1e) Erdos23Certificate90H8Core.autos38 auto Erdos23Certificate90H8Core.coefficient38
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x1e symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1e) Erdos23Certificate90H8Core.autos38 auto, listAveragedTwo_eq]

def rawGroup39 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group39.group.evaluate B (degreePrunedRootSource B 6 0xd70)

def semanticRows39 : List (ℕ × PairScoredRow 25 6 90 90 0xd70) := [
    (128451251080003420800000000000000, PairScoredRow.ofCut 0xd70 0x9 0x1010011000500d4 0x0)
  ]

theorem rowsOK39 : semanticRows39.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data39 := by
  simp only [semanticRows39, Erdos23Certificate90H8Core.data39, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup39 (B : AdjMatrix 8) : rawGroup39 B = Erdos23Certificate90H8Core.g39 B := by
  change (EvaluatedRootGroup.prunedPair 0xd70 semanticRows39).evaluate B
    (degreePrunedRootSource B 6 0xd70) = _
  exact core_pairScore 0xd70 semanticRows39 B _ _ rowsOK39

theorem tagGroup39 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup39 B = Erdos23Certificate90H8Core.tg39 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0xd70 (by decide +kernel)
  have auto := checkedAutos 6 0xd70 Erdos23Certificate90H8Core.autos39 Erdos23Certificate90H8Core.autOK39
  rw [coreGroup39 B]
  unfold Erdos23Certificate90H8Core.tg39 Erdos23Certificate90H8Core.g39
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd70 Erdos23Certificate90H8Core.autos39 auto separate _).symm

def rawGroup40 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group40.group.evaluate B (degreePrunedRootSource B 6 0x3)

def semanticRows40 : List (ℕ × PairScoredRow 25 6 90 90 0x3) := [
    (14859604938208060800000000000000, PairScoredRow.ofCut 0x3 0x6 0x5717170317030302 0x0),
    (118436129549268854400000000000000, PairScoredRow.ofCut 0x3 0x0 0x5757575657565640 0x0),
    (3101032863435386880000000000000, PairScoredRow.ofCut 0x3 0x0 0x5756565656565642 0x0),
    (4151761704425079360000000000000, PairScoredRow.ofCut 0x3 0x3d 0x404040504050545 0x0)
  ]

theorem rowsOK40 : semanticRows40.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data40 := by
  simp only [semanticRows40, Erdos23Certificate90H8Core.data40, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup40 (B : AdjMatrix 8) : rawGroup40 B = Erdos23Certificate90H8Core.g40 B := by
  change (EvaluatedRootGroup.prunedPair 0x3 semanticRows40).evaluate B
    (degreePrunedRootSource B 6 0x3) = _
  exact core_pairScore 0x3 semanticRows40 B _ _ rowsOK40

theorem tagGroup40 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup40 B = Erdos23Certificate90H8Core.tg40 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 6 0x3 Erdos23Certificate90H8Core.autos40 Erdos23Certificate90H8Core.autOK40
  rw [coreGroup40 B]
  unfold Erdos23Certificate90H8Core.tg40 Erdos23Certificate90H8Core.g40
  exact (core_taggedPairScore_eq B source.tags source.verified 0x3 Erdos23Certificate90H8Core.autos40 auto separate _).symm

def rawGroup41 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group41.group.evaluate B (degreePrunedRootSource B 4 0xc)

theorem coreGroup41 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup41 B = Erdos23Certificate90H8Core.g41 B := by
  have auto := checkedAutos 4 0xc Erdos23Certificate90H8Core.autos41 Erdos23Certificate90H8Core.autOK41
  unfold rawGroup41 Erdos23Certificate90H8Group41.group Erdos23Certificate90H8Core.g41 Erdos23Certificate90H8Core.coefficient41
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup41 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup41 B = Erdos23Certificate90H8Core.tg41 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0xc (by decide +kernel)
  have auto := checkedAutos 4 0xc Erdos23Certificate90H8Core.autos41 Erdos23Certificate90H8Core.autOK41
  rw [coreGroup41 B symm]
  unfold Erdos23Certificate90H8Core.tg41 Erdos23Certificate90H8Core.g41
  trans fastOrbitBlock 25 B (matrix 4 0xc) (listAveragedTwo (matrix 4 0xc) Erdos23Certificate90H8Core.coefficient41)
  · exact core_orbitGram 25 B (matrix 4 0xc) Erdos23Certificate90H8Core.autos41 auto Erdos23Certificate90H8Core.coefficient41
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xc symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xc) Erdos23Certificate90H8Core.autos41 auto, listAveragedTwo_eq]

def rawGroup42 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group42.group.evaluate B (degreePrunedRootSource B 6 0x4d)

def semanticRows42 : List (ℕ × PairScoredRow 25 6 90 90 0x4d) := [
    (73193168254296182400000000000000, PairScoredRow.ofCut 0x4d 0x1c 0x404042700040426 0x0),
    (63892358812265195520000000000000, PairScoredRow.ofCut 0x4d 0x12 0x1500153211001522 0x0),
    (8792442436613552640000000000000, PairScoredRow.ofCut 0x4d 0x1 0x1514143414141434 0x0)
  ]

theorem rowsOK42 : semanticRows42.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data42 := by
  simp only [semanticRows42, Erdos23Certificate90H8Core.data42, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup42 (B : AdjMatrix 8) : rawGroup42 B = Erdos23Certificate90H8Core.g42 B := by
  change (EvaluatedRootGroup.prunedPair 0x4d semanticRows42).evaluate B
    (degreePrunedRootSource B 6 0x4d) = _
  exact core_pairScore 0x4d semanticRows42 B _ _ rowsOK42

theorem tagGroup42 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup42 B = Erdos23Certificate90H8Core.tg42 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4d (by decide +kernel)
  have auto := checkedAutos 6 0x4d Erdos23Certificate90H8Core.autos42 Erdos23Certificate90H8Core.autOK42
  rw [coreGroup42 B]
  unfold Erdos23Certificate90H8Core.tg42 Erdos23Certificate90H8Core.g42
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4d Erdos23Certificate90H8Core.autos42 auto separate _).symm

def rawGroup43 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group43.group.evaluate B (degreePrunedRootSource B 6 0x4a3)

def semanticRows43 : List (ℕ × PairScoredRow 25 6 90 90 0x4a3) := [
    (2023372290815124480000000000000, PairScoredRow.ofCut 0x4a3 0xb 0x111011101110111 0x0)
  ]

theorem rowsOK43 : semanticRows43.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data43 := by
  simp only [semanticRows43, Erdos23Certificate90H8Core.data43, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup43 (B : AdjMatrix 8) : rawGroup43 B = Erdos23Certificate90H8Core.g43 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a3 semanticRows43).evaluate B
    (degreePrunedRootSource B 6 0x4a3) = _
  exact core_pairScore 0x4a3 semanticRows43 B _ _ rowsOK43

theorem tagGroup43 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup43 B = Erdos23Certificate90H8Core.tg43 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4a3 (by decide +kernel)
  have auto := checkedAutos 6 0x4a3 Erdos23Certificate90H8Core.autos43 Erdos23Certificate90H8Core.autOK43
  rw [coreGroup43 B]
  unfold Erdos23Certificate90H8Core.tg43 Erdos23Certificate90H8Core.g43
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a3 Erdos23Certificate90H8Core.autos43 auto separate _).symm

def rawGroup44 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group44.group.evaluate B (degreePrunedRootSource B 2 0x1)

theorem coreGroup44 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup44 B = Erdos23Certificate90H8Core.g44 B := by
  have auto := checkedAutos 2 0x1 Erdos23Certificate90H8Core.autos44 Erdos23Certificate90H8Core.autOK44
  unfold rawGroup44 Erdos23Certificate90H8Group44.group Erdos23Certificate90H8Core.g44 Erdos23Certificate90H8Core.coefficient44
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup44 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 2 Erdos23Certificate90H8Core.models2) : rawGroup44 B = Erdos23Certificate90H8Core.tg44 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate90H8Core.models2 Erdos23Certificate90H8Core.modelSeparation2
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 2 0x1 Erdos23Certificate90H8Core.autos44 Erdos23Certificate90H8Core.autOK44
  rw [coreGroup44 B symm]
  unfold Erdos23Certificate90H8Core.tg44 Erdos23Certificate90H8Core.g44
  trans fastOrbitBlock 25 B (matrix 2 0x1) (listAveragedTwo (matrix 2 0x1) Erdos23Certificate90H8Core.coefficient44)
  · exact core_orbitGram 25 B (matrix 2 0x1) Erdos23Certificate90H8Core.autos44 auto Erdos23Certificate90H8Core.coefficient44
  · symm
    apply orbitGramRoots_tagged_eq (k := 2) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 2 0x1) Erdos23Certificate90H8Core.autos44 auto, listAveragedTwo_eq]

def rawGroup45 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group45.group.evaluate B (degreePrunedRootSource B 1 0x0)

def rawGroup46 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group46.group.evaluate B (degreePrunedRootSource B 4 0x3)

theorem coreGroup46 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup46 B = Erdos23Certificate90H8Core.g46 B := by
  have auto := checkedAutos 4 0x3 Erdos23Certificate90H8Core.autos46 Erdos23Certificate90H8Core.autOK46
  unfold rawGroup46 Erdos23Certificate90H8Group46.group Erdos23Certificate90H8Core.g46 Erdos23Certificate90H8Core.coefficient46
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup46 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup46 B = Erdos23Certificate90H8Core.tg46 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 4 0x3 Erdos23Certificate90H8Core.autos46 Erdos23Certificate90H8Core.autOK46
  rw [coreGroup46 B symm]
  unfold Erdos23Certificate90H8Core.tg46 Erdos23Certificate90H8Core.g46
  trans fastOrbitBlock 25 B (matrix 4 0x3) (listAveragedTwo (matrix 4 0x3) Erdos23Certificate90H8Core.coefficient46)
  · exact core_orbitGram 25 B (matrix 4 0x3) Erdos23Certificate90H8Core.autos46 auto Erdos23Certificate90H8Core.coefficient46
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x3 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x3) Erdos23Certificate90H8Core.autos46 auto, listAveragedTwo_eq]

def rawGroup47 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group47.group.evaluate B (degreePrunedRootSource B 4 0xb)

theorem coreGroup47 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup47 B = Erdos23Certificate90H8Core.g47 B := by
  have auto := checkedAutos 4 0xb Erdos23Certificate90H8Core.autos47 Erdos23Certificate90H8Core.autOK47
  unfold rawGroup47 Erdos23Certificate90H8Group47.group Erdos23Certificate90H8Core.g47 Erdos23Certificate90H8Core.coefficient47
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup47 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup47 B = Erdos23Certificate90H8Core.tg47 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0xb (by decide +kernel)
  have auto := checkedAutos 4 0xb Erdos23Certificate90H8Core.autos47 Erdos23Certificate90H8Core.autOK47
  rw [coreGroup47 B symm]
  unfold Erdos23Certificate90H8Core.tg47 Erdos23Certificate90H8Core.g47
  trans fastOrbitBlock 25 B (matrix 4 0xb) (listAveragedTwo (matrix 4 0xb) Erdos23Certificate90H8Core.coefficient47)
  · exact core_orbitGram 25 B (matrix 4 0xb) Erdos23Certificate90H8Core.autos47 auto Erdos23Certificate90H8Core.coefficient47
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xb symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xb) Erdos23Certificate90H8Core.autos47 auto, listAveragedTwo_eq]

def rawGroup48 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group48.group.evaluate B (degreePrunedRootSource B 3 0x3)

theorem coreGroup48 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup48 B = Erdos23Certificate90H8Core.g48 B := by
  have auto := checkedAutos 3 0x3 Erdos23Certificate90H8Core.autos48 Erdos23Certificate90H8Core.autOK48
  unfold rawGroup48 Erdos23Certificate90H8Group48.group Erdos23Certificate90H8Core.g48 Erdos23Certificate90H8Core.coefficient48
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup48 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate90H8Core.models3) : rawGroup48 B = Erdos23Certificate90H8Core.tg48 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate90H8Core.models3 Erdos23Certificate90H8Core.modelSeparation3
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 3 0x3 Erdos23Certificate90H8Core.autos48 Erdos23Certificate90H8Core.autOK48
  rw [coreGroup48 B symm]
  unfold Erdos23Certificate90H8Core.tg48 Erdos23Certificate90H8Core.g48
  trans fastOrbitBlock 25 B (matrix 3 0x3) (listAveragedTwo (matrix 3 0x3) Erdos23Certificate90H8Core.coefficient48)
  · exact core_orbitGram 25 B (matrix 3 0x3) Erdos23Certificate90H8Core.autos48 auto Erdos23Certificate90H8Core.coefficient48
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x3 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x3) Erdos23Certificate90H8Core.autos48 auto, listAveragedTwo_eq]

def rawGroup49 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group49.group.evaluate B (degreePrunedRootSource B 4 0x1)

theorem coreGroup49 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup49 B = Erdos23Certificate90H8Core.g49 B := by
  have auto := checkedAutos 4 0x1 Erdos23Certificate90H8Core.autos49 Erdos23Certificate90H8Core.autOK49
  unfold rawGroup49 Erdos23Certificate90H8Group49.group Erdos23Certificate90H8Core.g49 Erdos23Certificate90H8Core.coefficient49
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup49 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup49 B = Erdos23Certificate90H8Core.tg49 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 4 0x1 Erdos23Certificate90H8Core.autos49 Erdos23Certificate90H8Core.autOK49
  rw [coreGroup49 B symm]
  unfold Erdos23Certificate90H8Core.tg49 Erdos23Certificate90H8Core.g49
  trans fastOrbitBlock 25 B (matrix 4 0x1) (listAveragedTwo (matrix 4 0x1) Erdos23Certificate90H8Core.coefficient49)
  · exact core_orbitGram 25 B (matrix 4 0x1) Erdos23Certificate90H8Core.autos49 auto Erdos23Certificate90H8Core.coefficient49
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1) Erdos23Certificate90H8Core.autos49 auto, listAveragedTwo_eq]

def rawGroup50 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group50.group.evaluate B (degreePrunedRootSource B 4 0xd)

theorem coreGroup50 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup50 B = Erdos23Certificate90H8Core.g50 B := by
  have auto := checkedAutos 4 0xd Erdos23Certificate90H8Core.autos50 Erdos23Certificate90H8Core.autOK50
  unfold rawGroup50 Erdos23Certificate90H8Group50.group Erdos23Certificate90H8Core.g50 Erdos23Certificate90H8Core.coefficient50
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup50 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup50 B = Erdos23Certificate90H8Core.tg50 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0xd (by decide +kernel)
  have auto := checkedAutos 4 0xd Erdos23Certificate90H8Core.autos50 Erdos23Certificate90H8Core.autOK50
  rw [coreGroup50 B symm]
  unfold Erdos23Certificate90H8Core.tg50 Erdos23Certificate90H8Core.g50
  trans fastOrbitBlock 25 B (matrix 4 0xd) (listAveragedTwo (matrix 4 0xd) Erdos23Certificate90H8Core.coefficient50)
  · exact core_orbitGram 25 B (matrix 4 0xd) Erdos23Certificate90H8Core.autos50 auto Erdos23Certificate90H8Core.coefficient50
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xd symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xd) Erdos23Certificate90H8Core.autos50 auto, listAveragedTwo_eq]

def rawGroup51 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group51.group.evaluate B (degreePrunedRootSource B 4 0x0)

theorem coreGroup51 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup51 B = Erdos23Certificate90H8Core.g51 B := by
  have auto := checkedAutos 4 0x0 Erdos23Certificate90H8Core.autos51 Erdos23Certificate90H8Core.autOK51
  unfold rawGroup51 Erdos23Certificate90H8Group51.group Erdos23Certificate90H8Core.g51 Erdos23Certificate90H8Core.coefficient51
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup51 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) : rawGroup51 B = Erdos23Certificate90H8Core.tg51 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    source.tags source.recognized 0x0 (by decide +kernel)
  have auto := checkedAutos 4 0x0 Erdos23Certificate90H8Core.autos51 Erdos23Certificate90H8Core.autOK51
  rw [coreGroup51 B symm]
  unfold Erdos23Certificate90H8Core.tg51 Erdos23Certificate90H8Core.g51
  trans fastOrbitBlock 25 B (matrix 4 0x0) (listAveragedTwo (matrix 4 0x0) Erdos23Certificate90H8Core.coefficient51)
  · exact core_orbitGram 25 B (matrix 4 0x0) Erdos23Certificate90H8Core.autos51 auto Erdos23Certificate90H8Core.coefficient51
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x0 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x0) Erdos23Certificate90H8Core.autos51 auto, listAveragedTwo_eq]

def rawGroup52 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group52.group.evaluate B (degreePrunedRootSource B 6 0x4a1)

def semanticRows52 : List (ℕ × PairScoredRow 25 6 90 90 0x4a1) := [
    (115331124048585984000, PairScoredRow.ofMoment 0x4a1 [(0x4, -18571), (0x5, 15874), (0x6, 15874), (0x8, 18571), (0x9, -15874), (0xa, -15874), (0x14, 40705), (0x15, 11357), (0x18, -40705), (0x19, -11357), (0x24, 40705), (0x26, 11357), (0x28, -40705), (0x2a, -11357), (0x34, 24073), (0x38, -24073)])
  ]

theorem rowsOK52 : semanticRows52.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate90H8Core.data52 := by
  simp only [semanticRows52, Erdos23Certificate90H8Core.data52, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup52 (B : AdjMatrix 8) : rawGroup52 B = Erdos23Certificate90H8Core.g52 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a1 semanticRows52).evaluate B
    (degreePrunedRootSource B 6 0x4a1) = _
  exact core_pairScore 0x4a1 semanticRows52 B _ _ rowsOK52

theorem tagGroup52 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) : rawGroup52 B = Erdos23Certificate90H8Core.tg52 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    source.tags source.recognized 0x4a1 (by decide +kernel)
  have auto := checkedAutos 6 0x4a1 Erdos23Certificate90H8Core.autos52 Erdos23Certificate90H8Core.autOK52
  rw [coreGroup52 B]
  unfold Erdos23Certificate90H8Core.tg52 Erdos23Certificate90H8Core.g52
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a1 Erdos23Certificate90H8Core.autos52 auto separate _).symm

def rawGroup53 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group53.group.evaluate B (degreePrunedRootSource B 3 0x0)

theorem coreGroup53 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup53 B = Erdos23Certificate90H8Core.g53 B := by
  have auto := checkedAutos 3 0x0 Erdos23Certificate90H8Core.autos53 Erdos23Certificate90H8Core.autOK53
  unfold rawGroup53 Erdos23Certificate90H8Group53.group Erdos23Certificate90H8Core.g53 Erdos23Certificate90H8Core.coefficient53
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup53 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate90H8Core.models3) : rawGroup53 B = Erdos23Certificate90H8Core.tg53 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate90H8Core.models3 Erdos23Certificate90H8Core.modelSeparation3
    source.tags source.recognized 0x0 (by decide +kernel)
  have auto := checkedAutos 3 0x0 Erdos23Certificate90H8Core.autos53 Erdos23Certificate90H8Core.autOK53
  rw [coreGroup53 B symm]
  unfold Erdos23Certificate90H8Core.tg53 Erdos23Certificate90H8Core.g53
  trans fastOrbitBlock 25 B (matrix 3 0x0) (listAveragedTwo (matrix 3 0x0) Erdos23Certificate90H8Core.coefficient53)
  · exact core_orbitGram 25 B (matrix 3 0x0) Erdos23Certificate90H8Core.autos53 auto Erdos23Certificate90H8Core.coefficient53
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x0 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x0) Erdos23Certificate90H8Core.autos53 auto, listAveragedTwo_eq]

def rawGroup54 (B : AdjMatrix 8) : ℤ := Erdos23Certificate90H8Group54.group.evaluate B (degreePrunedRootSource B 3 0x1)

theorem coreGroup54 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup54 B = Erdos23Certificate90H8Core.g54 B := by
  have auto := checkedAutos 3 0x1 Erdos23Certificate90H8Core.autos54 Erdos23Certificate90H8Core.autOK54
  unfold rawGroup54 Erdos23Certificate90H8Group54.group Erdos23Certificate90H8Core.g54 Erdos23Certificate90H8Core.coefficient54
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup54 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate90H8Core.models3) : rawGroup54 B = Erdos23Certificate90H8Core.tg54 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate90H8Core.models3 Erdos23Certificate90H8Core.modelSeparation3
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 3 0x1 Erdos23Certificate90H8Core.autos54 Erdos23Certificate90H8Core.autOK54
  rw [coreGroup54 B symm]
  unfold Erdos23Certificate90H8Core.tg54 Erdos23Certificate90H8Core.g54
  trans fastOrbitBlock 25 B (matrix 3 0x1) (listAveragedTwo (matrix 3 0x1) Erdos23Certificate90H8Core.coefficient54)
  · exact core_orbitGram 25 B (matrix 3 0x1) Erdos23Certificate90H8Core.autos54 auto Erdos23Certificate90H8Core.coefficient54
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x1) Erdos23Certificate90H8Core.autos54 auto, listAveragedTwo_eq]

theorem score_eq_groups (B : AdjMatrix 8) :
    score B = rawGroup0 B + (rawGroup1 B + (rawGroup2 B + (rawGroup3 B + (rawGroup4 B + (rawGroup5 B + (rawGroup6 B + (rawGroup7 B + (rawGroup8 B + (rawGroup9 B + (rawGroup10 B + (rawGroup11 B + (rawGroup12 B + (rawGroup13 B + (rawGroup14 B + (rawGroup15 B + (rawGroup16 B + (rawGroup17 B + (rawGroup18 B + (rawGroup19 B + (rawGroup20 B + (rawGroup21 B + (rawGroup22 B + (rawGroup23 B + (rawGroup24 B + (rawGroup25 B + (rawGroup26 B + (rawGroup27 B + (rawGroup28 B + (rawGroup29 B + (rawGroup30 B + (rawGroup31 B + (rawGroup32 B + (rawGroup33 B + (rawGroup34 B + (rawGroup35 B + (rawGroup36 B + (rawGroup37 B + (rawGroup38 B + (rawGroup39 B + (rawGroup40 B + (rawGroup41 B + (rawGroup42 B + (rawGroup43 B + (rawGroup44 B + (rawGroup45 B + (rawGroup46 B + (rawGroup47 B + (rawGroup48 B + (rawGroup49 B + (rawGroup50 B + (rawGroup51 B + (rawGroup52 B + (rawGroup53 B + (rawGroup54 B + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))) := rfl

end Erdos23Certificate90H8
