import Erdos23Certificate103R1H8CoreBridge
import Erdos23Certificate103R1H8CoreTagModelData
import FlagReplayCoreTagModels
import Erdos23Certificate103R1H8CoreAutomorphisms0
import Erdos23Certificate103R1H8CoreAutomorphisms8
import Erdos23Certificate103R1H8CoreAutomorphisms16
import Erdos23Certificate103R1H8CoreAutomorphisms24
import Erdos23Certificate103R1H8CoreAutomorphisms32
import Erdos23Certificate103R1H8CoreAutomorphisms40
import Erdos23Certificate103R1H8CoreAutomorphisms48

namespace Erdos23Certificate103R1H8
open Erdos23Enumeration
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

structure RootTagSource (B : AdjMatrix 8) (k : ℕ) (models : List ℕ) where
  tags : List (Erd23Core.RootTag 8)
  verified : Erd23Core.checkFootprintTags B k tags = true
  recognized : Erd23Core.checkTagLabels models tags = true

private theorem matrixAutosOK (k word : ℕ) (auto : List (List (Fin k)))
    (ok : auto = Erd23Core.prunedRoots (Erd23Core.matrix k word) (Erd23Core.matrix k word)) :
    auto = compactRootLists (matrix k word) k (matrix k word) := by
  rw [ok, core_matrix, ← degreePrunedRoots_eq]
  exact core_rootsWith _ _ _

theorem taggedGroupEq0 (B : AdjMatrix 8)
    (tagged : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    Erdos23Certificate103R1H8Core.gTagged0 B tagged.tags = Erdos23Certificate103R1H8Core.g0 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged0 Erdos23Certificate103R1H8Core.g0
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x1
    Erdos23Certificate103R1H8Core.taggedAutos0 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK0)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    tagged.tags tagged.recognized 0x1 (by decide +kernel)

theorem taggedGroupEq1 (B : AdjMatrix 8)
    (tagged : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    Erdos23Certificate103R1H8Core.gTagged1 B tagged.tags = Erdos23Certificate103R1H8Core.g1 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged1 Erdos23Certificate103R1H8Core.g1
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x3
    Erdos23Certificate103R1H8Core.taggedAutos1 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK1)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    tagged.tags tagged.recognized 0x3 (by decide +kernel)

theorem taggedGroupEq2 (B : AdjMatrix 8)
    (tagged : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) :
    Erdos23Certificate103R1H8Core.gTagged2 B tagged.tags = Erdos23Certificate103R1H8Core.g2 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged2 Erdos23Certificate103R1H8Core.g2
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0xb
    Erdos23Certificate103R1H8Core.taggedAutos2 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK2)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models4 Erdos23Certificate103R1H8Core.modelSeparation4
    tagged.tags tagged.recognized 0xb (by decide +kernel)

theorem taggedGroupEq3 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged3 B tagged.tags = Erdos23Certificate103R1H8Core.g3 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged3 Erdos23Certificate103R1H8Core.g3
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x0
    Erdos23Certificate103R1H8Core.taggedAutos3 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK3)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x0 (by decide +kernel)

theorem taggedGroupEq4 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged4 B tagged.tags = Erdos23Certificate103R1H8Core.g4 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged4 Erdos23Certificate103R1H8Core.g4
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x4b
    Erdos23Certificate103R1H8Core.taggedAutos4 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK4)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x4b (by decide +kernel)

theorem taggedGroupEq5 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged5 B tagged.tags = Erdos23Certificate103R1H8Core.g5 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged5 Erdos23Certificate103R1H8Core.g5
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0xc
    Erdos23Certificate103R1H8Core.taggedAutos5 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK5)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0xc (by decide +kernel)

theorem taggedGroupEq6 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged6 B tagged.tags = Erdos23Certificate103R1H8Core.g6 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged6 Erdos23Certificate103R1H8Core.g6
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x4c
    Erdos23Certificate103R1H8Core.taggedAutos6 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK6)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x4c (by decide +kernel)

theorem taggedGroupEq7 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged7 B tagged.tags = Erdos23Certificate103R1H8Core.g7 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged7 Erdos23Certificate103R1H8Core.g7
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0xde
    Erdos23Certificate103R1H8Core.taggedAutos7 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK7)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0xde (by decide +kernel)

theorem taggedGroupEq8 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged8 B tagged.tags = Erdos23Certificate103R1H8Core.g8 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged8 Erdos23Certificate103R1H8Core.g8
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x0
    Erdos23Certificate103R1H8Core.taggedAutos8 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK8)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x0 (by decide +kernel)

theorem taggedGroupEq9 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged9 B tagged.tags = Erdos23Certificate103R1H8Core.g9 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged9 Erdos23Certificate103R1H8Core.g9
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x3
    Erdos23Certificate103R1H8Core.taggedAutos9 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK9)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x3 (by decide +kernel)

theorem taggedGroupEq10 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged10 B tagged.tags = Erdos23Certificate103R1H8Core.g10 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged10 Erdos23Certificate103R1H8Core.g10
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xb
    Erdos23Certificate103R1H8Core.taggedAutos10 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK10)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xb (by decide +kernel)

theorem taggedGroupEq11 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged11 B tagged.tags = Erdos23Certificate103R1H8Core.g11 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged11 Erdos23Certificate103R1H8Core.g11
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4b
    Erdos23Certificate103R1H8Core.taggedAutos11 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK11)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4b (by decide +kernel)

theorem taggedGroupEq12 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged12 B tagged.tags = Erdos23Certificate103R1H8Core.g12 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged12 Erdos23Certificate103R1H8Core.g12
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4c
    Erdos23Certificate103R1H8Core.taggedAutos12 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK12)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4c (by decide +kernel)

theorem taggedGroupEq13 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged13 B tagged.tags = Erdos23Certificate103R1H8Core.g13 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged13 Erdos23Certificate103R1H8Core.g13
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xd
    Erdos23Certificate103R1H8Core.taggedAutos13 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK13)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xd (by decide +kernel)

theorem taggedGroupEq14 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged14 B tagged.tags = Erdos23Certificate103R1H8Core.g14 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged14 Erdos23Certificate103R1H8Core.g14
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4d
    Erdos23Certificate103R1H8Core.taggedAutos14 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK14)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4d (by decide +kernel)

theorem taggedGroupEq15 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged15 B tagged.tags = Erdos23Certificate103R1H8Core.g15 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged15 Erdos23Certificate103R1H8Core.g15
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x44d
    Erdos23Certificate103R1H8Core.taggedAutos15 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK15)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x44d (by decide +kernel)

theorem taggedGroupEq16 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged16 B tagged.tags = Erdos23Certificate103R1H8Core.g16 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged16 Erdos23Certificate103R1H8Core.g16
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x56
    Erdos23Certificate103R1H8Core.taggedAutos16 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK16)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x56 (by decide +kernel)

theorem taggedGroupEq17 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged17 B tagged.tags = Erdos23Certificate103R1H8Core.g17 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged17 Erdos23Certificate103R1H8Core.g17
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x5e
    Erdos23Certificate103R1H8Core.taggedAutos17 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK17)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x5e (by decide +kernel)

theorem taggedGroupEq18 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged18 B tagged.tags = Erdos23Certificate103R1H8Core.g18 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged18 Erdos23Certificate103R1H8Core.g18
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x454
    Erdos23Certificate103R1H8Core.taggedAutos18 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK18)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x454 (by decide +kernel)

theorem taggedGroupEq19 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged19 B tagged.tags = Erdos23Certificate103R1H8Core.g19 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged19 Erdos23Certificate103R1H8Core.g19
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x455
    Erdos23Certificate103R1H8Core.taggedAutos19 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK19)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x455 (by decide +kernel)

theorem taggedGroupEq20 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged20 B tagged.tags = Erdos23Certificate103R1H8Core.g20 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged20 Erdos23Certificate103R1H8Core.g20
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x45e
    Erdos23Certificate103R1H8Core.taggedAutos20 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK20)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x45e (by decide +kernel)

theorem taggedGroupEq21 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged21 B tagged.tags = Erdos23Certificate103R1H8Core.g21 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged21 Erdos23Certificate103R1H8Core.g21
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4a1
    Erdos23Certificate103R1H8Core.taggedAutos21 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK21)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4a1 (by decide +kernel)

theorem taggedGroupEq22 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged22 B tagged.tags = Erdos23Certificate103R1H8Core.g22 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged22 Erdos23Certificate103R1H8Core.g22
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4a3
    Erdos23Certificate103R1H8Core.taggedAutos22 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK22)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4a3 (by decide +kernel)

theorem taggedGroupEq23 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged23 B tagged.tags = Erdos23Certificate103R1H8Core.g23 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged23 Erdos23Certificate103R1H8Core.g23
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x49e
    Erdos23Certificate103R1H8Core.taggedAutos23 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK23)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x49e (by decide +kernel)

theorem taggedGroupEq24 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged24 B tagged.tags = Erdos23Certificate103R1H8Core.g24 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged24 Erdos23Certificate103R1H8Core.g24
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xde
    Erdos23Certificate103R1H8Core.taggedAutos24 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK24)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xde (by decide +kernel)

theorem taggedGroupEq25 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged25 B tagged.tags = Erdos23Certificate103R1H8Core.g25 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged25 Erdos23Certificate103R1H8Core.g25
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4de
    Erdos23Certificate103R1H8Core.taggedAutos25 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK25)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4de (by decide +kernel)

theorem taggedGroupEq26 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged26 B tagged.tags = Erdos23Certificate103R1H8Core.g26 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged26 Erdos23Certificate103R1H8Core.g26
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4ac
    Erdos23Certificate103R1H8Core.taggedAutos26 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK26)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4ac (by decide +kernel)

theorem taggedGroupEq27 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged27 B tagged.tags = Erdos23Certificate103R1H8Core.g27 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged27 Erdos23Certificate103R1H8Core.g27
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xec
    Erdos23Certificate103R1H8Core.taggedAutos27 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK27)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xec (by decide +kernel)

theorem taggedGroupEq28 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged28 B tagged.tags = Erdos23Certificate103R1H8Core.g28 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged28 Erdos23Certificate103R1H8Core.g28
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4ec
    Erdos23Certificate103R1H8Core.taggedAutos28 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK28)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4ec (by decide +kernel)

theorem taggedGroupEq29 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged29 B tagged.tags = Erdos23Certificate103R1H8Core.g29 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged29 Erdos23Certificate103R1H8Core.g29
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4ad
    Erdos23Certificate103R1H8Core.taggedAutos29 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK29)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4ad (by decide +kernel)

theorem taggedGroupEq30 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged30 B tagged.tags = Erdos23Certificate103R1H8Core.g30 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged30 Erdos23Certificate103R1H8Core.g30
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xce0
    Erdos23Certificate103R1H8Core.taggedAutos30 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK30)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xce0 (by decide +kernel)

theorem taggedGroupEq31 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged31 B tagged.tags = Erdos23Certificate103R1H8Core.g31 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged31 Erdos23Certificate103R1H8Core.g31
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xce2
    Erdos23Certificate103R1H8Core.taggedAutos31 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK31)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xce2 (by decide +kernel)

theorem taggedGroupEq32 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged32 B tagged.tags = Erdos23Certificate103R1H8Core.g32 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged32 Erdos23Certificate103R1H8Core.g32
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xce6
    Erdos23Certificate103R1H8Core.taggedAutos32 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK32)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xce6 (by decide +kernel)

theorem taggedGroupEq33 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged33 B tagged.tags = Erdos23Certificate103R1H8Core.g33 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged33 Erdos23Certificate103R1H8Core.g33
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xcde
    Erdos23Certificate103R1H8Core.taggedAutos33 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK33)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xcde (by decide +kernel)

theorem taggedGroupEq34 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged34 B tagged.tags = Erdos23Certificate103R1H8Core.g34 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged34 Erdos23Certificate103R1H8Core.g34
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xcec
    Erdos23Certificate103R1H8Core.taggedAutos34 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK34)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xcec (by decide +kernel)

theorem taggedGroupEq35 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged35 B tagged.tags = Erdos23Certificate103R1H8Core.g35 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged35 Erdos23Certificate103R1H8Core.g35
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xd70
    Erdos23Certificate103R1H8Core.taggedAutos35 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK35)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xd70 (by decide +kernel)

theorem taggedGroupEq36 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged36 B tagged.tags = Erdos23Certificate103R1H8Core.g36 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged36 Erdos23Certificate103R1H8Core.g36
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xd78
    Erdos23Certificate103R1H8Core.taggedAutos36 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK36)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xd78 (by decide +kernel)

theorem taggedGroupEq37 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged37 B tagged.tags = Erdos23Certificate103R1H8Core.g37 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged37 Erdos23Certificate103R1H8Core.g37
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xdf8
    Erdos23Certificate103R1H8Core.taggedAutos37 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK37)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xdf8 (by decide +kernel)

theorem taggedGroupEq38 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged38 B tagged.tags = Erdos23Certificate103R1H8Core.g38 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged38 Erdos23Certificate103R1H8Core.g38
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x1
    Erdos23Certificate103R1H8Core.taggedAutos38 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK38)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x1 (by decide +kernel)

theorem taggedGroupEq39 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged39 B tagged.tags = Erdos23Certificate103R1H8Core.g39 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged39 Erdos23Certificate103R1H8Core.g39
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0xc
    Erdos23Certificate103R1H8Core.taggedAutos39 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK39)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0xc (by decide +kernel)

theorem taggedGroupEq40 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged40 B tagged.tags = Erdos23Certificate103R1H8Core.g40 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged40 Erdos23Certificate103R1H8Core.g40
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x44c
    Erdos23Certificate103R1H8Core.taggedAutos40 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK40)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x44c (by decide +kernel)

theorem taggedGroupEq41 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged41 B tagged.tags = Erdos23Certificate103R1H8Core.g41 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged41 Erdos23Certificate103R1H8Core.g41
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x1e
    Erdos23Certificate103R1H8Core.taggedAutos41 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK41)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x1e (by decide +kernel)

theorem taggedGroupEq42 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged42 B tagged.tags = Erdos23Certificate103R1H8Core.g42 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged42 Erdos23Certificate103R1H8Core.g42
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x456
    Erdos23Certificate103R1H8Core.taggedAutos42 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK42)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x456 (by decide +kernel)

theorem taggedGroupEq43 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged43 B tagged.tags = Erdos23Certificate103R1H8Core.g43 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged43 Erdos23Certificate103R1H8Core.g43
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x4a0
    Erdos23Certificate103R1H8Core.taggedAutos43 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK43)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x4a0 (by decide +kernel)

theorem taggedGroupEq44 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged44 B tagged.tags = Erdos23Certificate103R1H8Core.g44 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged44 Erdos23Certificate103R1H8Core.g44
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x44b
    Erdos23Certificate103R1H8Core.taggedAutos44 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK44)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x44b (by decide +kernel)

theorem taggedGroupEq45 (B : AdjMatrix 8)
    (tagged : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.gTagged45 B tagged.tags = Erdos23Certificate103R1H8Core.g45 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged45 Erdos23Certificate103R1H8Core.g45
  apply core_taggedPairScore_eq B tagged.tags tagged.verified 0x1df8
    Erdos23Certificate103R1H8Core.taggedAutos45 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK45)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models6 Erdos23Certificate103R1H8Core.modelSeparation6
    tagged.tags tagged.recognized 0x1df8 (by decide +kernel)

theorem taggedGroupEq46 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged46 B tagged.tags = Erdos23Certificate103R1H8Core.g46 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged46 Erdos23Certificate103R1H8Core.g46
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x1
    Erdos23Certificate103R1H8Core.taggedAutos46 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK46)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x1 (by decide +kernel)

theorem taggedGroupEq47 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged47 B tagged.tags = Erdos23Certificate103R1H8Core.g47 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged47 Erdos23Certificate103R1H8Core.g47
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x4d
    Erdos23Certificate103R1H8Core.taggedAutos47 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK47)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x4d (by decide +kernel)

theorem taggedGroupEq48 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged48 B tagged.tags = Erdos23Certificate103R1H8Core.g48 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged48 Erdos23Certificate103R1H8Core.g48
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x56
    Erdos23Certificate103R1H8Core.taggedAutos48 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK48)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x56 (by decide +kernel)

theorem taggedGroupEq49 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged49 B tagged.tags = Erdos23Certificate103R1H8Core.g49 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged49 Erdos23Certificate103R1H8Core.g49
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x1e
    Erdos23Certificate103R1H8Core.taggedAutos49 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK49)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x1e (by decide +kernel)

theorem taggedGroupEq50 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged50 B tagged.tags = Erdos23Certificate103R1H8Core.g50 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged50 Erdos23Certificate103R1H8Core.g50
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0x3
    Erdos23Certificate103R1H8Core.taggedAutos50 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK50)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0x3 (by decide +kernel)

theorem taggedGroupEq51 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged51 B tagged.tags = Erdos23Certificate103R1H8Core.g51 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged51 Erdos23Certificate103R1H8Core.g51
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0xb
    Erdos23Certificate103R1H8Core.taggedAutos51 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK51)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0xb (by decide +kernel)

theorem taggedGroupEq52 (B : AdjMatrix 8)
    (tagged : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5) :
    Erdos23Certificate103R1H8Core.gTagged52 B tagged.tags = Erdos23Certificate103R1H8Core.g52 B := by
  unfold Erdos23Certificate103R1H8Core.gTagged52 Erdos23Certificate103R1H8Core.g52
  apply core_taggedPlainScore_eq B tagged.tags tagged.verified 0xd
    Erdos23Certificate103R1H8Core.taggedAutos52 (matrixAutosOK _ _ _ Erdos23Certificate103R1H8Core.autosOK52)
  exact tag_model_separated Erdos23Certificate103R1H8Core.models5 Erdos23Certificate103R1H8Core.modelSeparation5
    tagged.tags tagged.recognized 0xd (by decide +kernel)

theorem taggedBlockEq0 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged0 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b0 B := by
  change Erdos23Certificate103R1H8Core.gTagged0 B tag4.tags + (Erdos23Certificate103R1H8Core.gTagged1 B tag4.tags + (Erdos23Certificate103R1H8Core.gTagged2 B tag4.tags + 0)) = Erdos23Certificate103R1H8Core.g0 B + (Erdos23Certificate103R1H8Core.g1 B + (Erdos23Certificate103R1H8Core.g2 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq0 B tag4) (congrArg₂ Int.add (taggedGroupEq1 B tag4) (congrArg₂ Int.add (taggedGroupEq2 B tag4) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq1 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged1 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b1 B := by
  change Erdos23Certificate103R1H8Core.gTagged3 B tag5.tags + 0 = Erdos23Certificate103R1H8Core.g3 B + 0
  have scores := congrArg₂ Int.add (taggedGroupEq3 B tag5) ((rfl : (0 : Int) = 0))
  exact scores

theorem taggedBlockEq2 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged2 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b2 B := by
  change Erdos23Certificate103R1H8Core.gTagged4 B tag5.tags + (Erdos23Certificate103R1H8Core.gTagged5 B tag5.tags + (Erdos23Certificate103R1H8Core.gTagged6 B tag5.tags + 0)) = Erdos23Certificate103R1H8Core.g4 B + (Erdos23Certificate103R1H8Core.g5 B + (Erdos23Certificate103R1H8Core.g6 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq4 B tag5) (congrArg₂ Int.add (taggedGroupEq5 B tag5) (congrArg₂ Int.add (taggedGroupEq6 B tag5) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq3 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged3 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b3 B := by
  change Erdos23Certificate103R1H8Core.gTagged7 B tag5.tags + 0 = Erdos23Certificate103R1H8Core.g7 B + 0
  have scores := congrArg₂ Int.add (taggedGroupEq7 B tag5) ((rfl : (0 : Int) = 0))
  exact scores

theorem taggedBlockEq4 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged4 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b4 B := by
  change Erdos23Certificate103R1H8Core.gTagged8 B tag6.tags + 0 = Erdos23Certificate103R1H8Core.g8 B + 0
  have scores := congrArg₂ Int.add (taggedGroupEq8 B tag6) ((rfl : (0 : Int) = 0))
  exact scores

theorem taggedBlockEq5 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged5 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b5 B := by
  change Erdos23Certificate103R1H8Core.gTagged9 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged10 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged11 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g9 B + (Erdos23Certificate103R1H8Core.g10 B + (Erdos23Certificate103R1H8Core.g11 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq9 B tag6) (congrArg₂ Int.add (taggedGroupEq10 B tag6) (congrArg₂ Int.add (taggedGroupEq11 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq6 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged6 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b6 B := by
  change Erdos23Certificate103R1H8Core.gTagged12 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged13 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged14 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g12 B + (Erdos23Certificate103R1H8Core.g13 B + (Erdos23Certificate103R1H8Core.g14 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq12 B tag6) (congrArg₂ Int.add (taggedGroupEq13 B tag6) (congrArg₂ Int.add (taggedGroupEq14 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq7 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged7 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b7 B := by
  change Erdos23Certificate103R1H8Core.gTagged15 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged16 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged17 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g15 B + (Erdos23Certificate103R1H8Core.g16 B + (Erdos23Certificate103R1H8Core.g17 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq15 B tag6) (congrArg₂ Int.add (taggedGroupEq16 B tag6) (congrArg₂ Int.add (taggedGroupEq17 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq8 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged8 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b8 B := by
  change Erdos23Certificate103R1H8Core.gTagged18 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged19 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged20 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g18 B + (Erdos23Certificate103R1H8Core.g19 B + (Erdos23Certificate103R1H8Core.g20 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq18 B tag6) (congrArg₂ Int.add (taggedGroupEq19 B tag6) (congrArg₂ Int.add (taggedGroupEq20 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq9 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged9 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b9 B := by
  change Erdos23Certificate103R1H8Core.gTagged21 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged22 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged23 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g21 B + (Erdos23Certificate103R1H8Core.g22 B + (Erdos23Certificate103R1H8Core.g23 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq21 B tag6) (congrArg₂ Int.add (taggedGroupEq22 B tag6) (congrArg₂ Int.add (taggedGroupEq23 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq10 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged10 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b10 B := by
  change Erdos23Certificate103R1H8Core.gTagged24 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged25 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged26 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g24 B + (Erdos23Certificate103R1H8Core.g25 B + (Erdos23Certificate103R1H8Core.g26 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq24 B tag6) (congrArg₂ Int.add (taggedGroupEq25 B tag6) (congrArg₂ Int.add (taggedGroupEq26 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq11 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged11 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b11 B := by
  change Erdos23Certificate103R1H8Core.gTagged27 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged28 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged29 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g27 B + (Erdos23Certificate103R1H8Core.g28 B + (Erdos23Certificate103R1H8Core.g29 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq27 B tag6) (congrArg₂ Int.add (taggedGroupEq28 B tag6) (congrArg₂ Int.add (taggedGroupEq29 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq12 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged12 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b12 B := by
  change Erdos23Certificate103R1H8Core.gTagged30 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged31 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged32 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g30 B + (Erdos23Certificate103R1H8Core.g31 B + (Erdos23Certificate103R1H8Core.g32 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq30 B tag6) (congrArg₂ Int.add (taggedGroupEq31 B tag6) (congrArg₂ Int.add (taggedGroupEq32 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq13 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged13 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b13 B := by
  change Erdos23Certificate103R1H8Core.gTagged33 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged34 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged35 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g33 B + (Erdos23Certificate103R1H8Core.g34 B + (Erdos23Certificate103R1H8Core.g35 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq33 B tag6) (congrArg₂ Int.add (taggedGroupEq34 B tag6) (congrArg₂ Int.add (taggedGroupEq35 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq14 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged14 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b14 B := by
  change Erdos23Certificate103R1H8Core.gTagged36 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged37 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged38 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g36 B + (Erdos23Certificate103R1H8Core.g37 B + (Erdos23Certificate103R1H8Core.g38 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq36 B tag6) (congrArg₂ Int.add (taggedGroupEq37 B tag6) (congrArg₂ Int.add (taggedGroupEq38 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq15 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged15 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b15 B := by
  change Erdos23Certificate103R1H8Core.gTagged39 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged40 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged41 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g39 B + (Erdos23Certificate103R1H8Core.g40 B + (Erdos23Certificate103R1H8Core.g41 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq39 B tag6) (congrArg₂ Int.add (taggedGroupEq40 B tag6) (congrArg₂ Int.add (taggedGroupEq41 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq16 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged16 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b16 B := by
  change Erdos23Certificate103R1H8Core.gTagged42 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged43 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged44 B tag6.tags + 0)) = Erdos23Certificate103R1H8Core.g42 B + (Erdos23Certificate103R1H8Core.g43 B + (Erdos23Certificate103R1H8Core.g44 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq42 B tag6) (congrArg₂ Int.add (taggedGroupEq43 B tag6) (congrArg₂ Int.add (taggedGroupEq44 B tag6) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq17 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged17 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b17 B := by
  change Erdos23Certificate103R1H8Core.gTagged45 B tag6.tags + (Erdos23Certificate103R1H8Core.gTagged46 B tag5.tags + (Erdos23Certificate103R1H8Core.gTagged47 B tag5.tags + 0)) = Erdos23Certificate103R1H8Core.g45 B + (Erdos23Certificate103R1H8Core.g46 B + (Erdos23Certificate103R1H8Core.g47 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq45 B tag6) (congrArg₂ Int.add (taggedGroupEq46 B tag5) (congrArg₂ Int.add (taggedGroupEq47 B tag5) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq18 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged18 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b18 B := by
  change Erdos23Certificate103R1H8Core.gTagged48 B tag5.tags + (Erdos23Certificate103R1H8Core.gTagged49 B tag5.tags + (Erdos23Certificate103R1H8Core.gTagged50 B tag5.tags + 0)) = Erdos23Certificate103R1H8Core.g48 B + (Erdos23Certificate103R1H8Core.g49 B + (Erdos23Certificate103R1H8Core.g50 B + 0))
  have scores := congrArg₂ Int.add (taggedGroupEq48 B tag5) (congrArg₂ Int.add (taggedGroupEq49 B tag5) (congrArg₂ Int.add (taggedGroupEq50 B tag5) ((rfl : (0 : Int) = 0))))
  exact scores

theorem taggedBlockEq19 (B : AdjMatrix 8)
    (tag4 : RootTagSource B 4 Erdos23Certificate103R1H8Core.models4) (tag5 : RootTagSource B 5 Erdos23Certificate103R1H8Core.models5)
    (tag6 : RootTagSource B 6 Erdos23Certificate103R1H8Core.models6) :
    Erdos23Certificate103R1H8Core.bTagged19 B tag4.tags tag5.tags tag6.tags = Erdos23Certificate103R1H8Core.b19 B := by
  change Erdos23Certificate103R1H8Core.gTagged51 B tag5.tags + (Erdos23Certificate103R1H8Core.gTagged52 B tag5.tags + 0) = Erdos23Certificate103R1H8Core.g51 B + (Erdos23Certificate103R1H8Core.g52 B + 0)
  have scores := congrArg₂ Int.add (taggedGroupEq51 B tag5) (congrArg₂ Int.add (taggedGroupEq52 B tag5) ((rfl : (0 : Int) = 0)))
  exact scores

end Erdos23Certificate103R1H8
