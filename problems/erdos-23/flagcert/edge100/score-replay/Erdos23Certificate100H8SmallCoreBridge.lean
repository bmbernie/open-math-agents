import Erdos23Certificate100H8SmallScore
import Erdos23Certificate100H8SmallCoreData
import FlagReplayCorePair
import FlagReplayTaggedOrbit
import FlagReplayCoreTagModels

namespace Erdos23Certificate100H8Small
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

def rawGroup0 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup0.group.evaluate B (degreePrunedRootSource B 1 0x0)

def rawGroup1 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup1.group.evaluate B (degreePrunedRootSource B 3 0x0)

theorem coreGroup1 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup1 B = Erdos23Certificate100H8SmallCore.g1 B := by
  have auto := checkedAutos 3 0x0 Erdos23Certificate100H8SmallCore.autos1 Erdos23Certificate100H8SmallCore.autOK1
  unfold rawGroup1 Erdos23Certificate100H8SmallGroup1.group Erdos23Certificate100H8SmallCore.g1 Erdos23Certificate100H8SmallCore.coefficient1
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup1 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate100H8SmallTags.models3) : rawGroup1 B = Erdos23Certificate100H8SmallCore.tg1 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models3 Erdos23Certificate100H8SmallTags.modelSeparation3
    source.tags source.recognized 0x0 (by decide +kernel)
  have auto := checkedAutos 3 0x0 Erdos23Certificate100H8SmallCore.autos1 Erdos23Certificate100H8SmallCore.autOK1
  rw [coreGroup1 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg1 Erdos23Certificate100H8SmallCore.g1
  trans fastOrbitBlock 25 B (matrix 3 0x0) (listAveragedTwo (matrix 3 0x0) Erdos23Certificate100H8SmallCore.coefficient1)
  · exact core_orbitGram 25 B (matrix 3 0x0) Erdos23Certificate100H8SmallCore.autos1 auto Erdos23Certificate100H8SmallCore.coefficient1
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x0 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x0) Erdos23Certificate100H8SmallCore.autos1 auto, listAveragedTwo_eq]

def rawGroup2 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup2.group.evaluate B (degreePrunedRootSource B 3 0x1)

theorem coreGroup2 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup2 B = Erdos23Certificate100H8SmallCore.g2 B := by
  have auto := checkedAutos 3 0x1 Erdos23Certificate100H8SmallCore.autos2 Erdos23Certificate100H8SmallCore.autOK2
  unfold rawGroup2 Erdos23Certificate100H8SmallGroup2.group Erdos23Certificate100H8SmallCore.g2 Erdos23Certificate100H8SmallCore.coefficient2
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup2 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate100H8SmallTags.models3) : rawGroup2 B = Erdos23Certificate100H8SmallCore.tg2 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models3 Erdos23Certificate100H8SmallTags.modelSeparation3
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 3 0x1 Erdos23Certificate100H8SmallCore.autos2 Erdos23Certificate100H8SmallCore.autOK2
  rw [coreGroup2 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg2 Erdos23Certificate100H8SmallCore.g2
  trans fastOrbitBlock 25 B (matrix 3 0x1) (listAveragedTwo (matrix 3 0x1) Erdos23Certificate100H8SmallCore.coefficient2)
  · exact core_orbitGram 25 B (matrix 3 0x1) Erdos23Certificate100H8SmallCore.autos2 auto Erdos23Certificate100H8SmallCore.coefficient2
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x1) Erdos23Certificate100H8SmallCore.autos2 auto, listAveragedTwo_eq]

def rawGroup3 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup3.group.evaluate B (degreePrunedRootSource B 3 0x3)

theorem coreGroup3 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup3 B = Erdos23Certificate100H8SmallCore.g3 B := by
  have auto := checkedAutos 3 0x3 Erdos23Certificate100H8SmallCore.autos3 Erdos23Certificate100H8SmallCore.autOK3
  unfold rawGroup3 Erdos23Certificate100H8SmallGroup3.group Erdos23Certificate100H8SmallCore.g3 Erdos23Certificate100H8SmallCore.coefficient3
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup3 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 3 Erdos23Certificate100H8SmallTags.models3) : rawGroup3 B = Erdos23Certificate100H8SmallCore.tg3 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models3 Erdos23Certificate100H8SmallTags.modelSeparation3
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 3 0x3 Erdos23Certificate100H8SmallCore.autos3 Erdos23Certificate100H8SmallCore.autOK3
  rw [coreGroup3 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg3 Erdos23Certificate100H8SmallCore.g3
  trans fastOrbitBlock 25 B (matrix 3 0x3) (listAveragedTwo (matrix 3 0x3) Erdos23Certificate100H8SmallCore.coefficient3)
  · exact core_orbitGram 25 B (matrix 3 0x3) Erdos23Certificate100H8SmallCore.autos3 auto Erdos23Certificate100H8SmallCore.coefficient3
  · symm
    apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x3 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 3 0x3) Erdos23Certificate100H8SmallCore.autos3 auto, listAveragedTwo_eq]

def rawGroup4 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup4.group.evaluate B (degreePrunedRootSource B 4 0x0)

theorem coreGroup4 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup4 B = Erdos23Certificate100H8SmallCore.g4 B := by
  have auto := checkedAutos 4 0x0 Erdos23Certificate100H8SmallCore.autos4 Erdos23Certificate100H8SmallCore.autOK4
  unfold rawGroup4 Erdos23Certificate100H8SmallGroup4.group Erdos23Certificate100H8SmallCore.g4 Erdos23Certificate100H8SmallCore.coefficient4
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup4 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate100H8SmallTags.models4) : rawGroup4 B = Erdos23Certificate100H8SmallCore.tg4 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models4 Erdos23Certificate100H8SmallTags.modelSeparation4
    source.tags source.recognized 0x0 (by decide +kernel)
  have auto := checkedAutos 4 0x0 Erdos23Certificate100H8SmallCore.autos4 Erdos23Certificate100H8SmallCore.autOK4
  rw [coreGroup4 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg4 Erdos23Certificate100H8SmallCore.g4
  trans fastOrbitBlock 25 B (matrix 4 0x0) (listAveragedTwo (matrix 4 0x0) Erdos23Certificate100H8SmallCore.coefficient4)
  · exact core_orbitGram 25 B (matrix 4 0x0) Erdos23Certificate100H8SmallCore.autos4 auto Erdos23Certificate100H8SmallCore.coefficient4
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x0 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x0) Erdos23Certificate100H8SmallCore.autos4 auto, listAveragedTwo_eq]

def rawGroup5 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup5.group.evaluate B (degreePrunedRootSource B 4 0x1)

def rawGroup6 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup6.group.evaluate B (degreePrunedRootSource B 4 0x1)

theorem coreGroup6 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup6 B = Erdos23Certificate100H8SmallCore.g6 B := by
  have auto := checkedAutos 4 0x1 Erdos23Certificate100H8SmallCore.autos6 Erdos23Certificate100H8SmallCore.autOK6
  unfold rawGroup6 Erdos23Certificate100H8SmallGroup6.group Erdos23Certificate100H8SmallCore.g6 Erdos23Certificate100H8SmallCore.coefficient6
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup6 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate100H8SmallTags.models4) : rawGroup6 B = Erdos23Certificate100H8SmallCore.tg6 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models4 Erdos23Certificate100H8SmallTags.modelSeparation4
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 4 0x1 Erdos23Certificate100H8SmallCore.autos6 Erdos23Certificate100H8SmallCore.autOK6
  rw [coreGroup6 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg6 Erdos23Certificate100H8SmallCore.g6
  trans fastOrbitBlock 25 B (matrix 4 0x1) (listAveragedTwo (matrix 4 0x1) Erdos23Certificate100H8SmallCore.coefficient6)
  · exact core_orbitGram 25 B (matrix 4 0x1) Erdos23Certificate100H8SmallCore.autos6 auto Erdos23Certificate100H8SmallCore.coefficient6
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x1 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1) Erdos23Certificate100H8SmallCore.autos6 auto, listAveragedTwo_eq]

def rawGroup7 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup7.group.evaluate B (degreePrunedRootSource B 4 0x3)

theorem coreGroup7 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup7 B = Erdos23Certificate100H8SmallCore.g7 B := by
  have auto := checkedAutos 4 0x3 Erdos23Certificate100H8SmallCore.autos7 Erdos23Certificate100H8SmallCore.autOK7
  unfold rawGroup7 Erdos23Certificate100H8SmallGroup7.group Erdos23Certificate100H8SmallCore.g7 Erdos23Certificate100H8SmallCore.coefficient7
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup7 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate100H8SmallTags.models4) : rawGroup7 B = Erdos23Certificate100H8SmallCore.tg7 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models4 Erdos23Certificate100H8SmallTags.modelSeparation4
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 4 0x3 Erdos23Certificate100H8SmallCore.autos7 Erdos23Certificate100H8SmallCore.autOK7
  rw [coreGroup7 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg7 Erdos23Certificate100H8SmallCore.g7
  trans fastOrbitBlock 25 B (matrix 4 0x3) (listAveragedTwo (matrix 4 0x3) Erdos23Certificate100H8SmallCore.coefficient7)
  · exact core_orbitGram 25 B (matrix 4 0x3) Erdos23Certificate100H8SmallCore.autos7 auto Erdos23Certificate100H8SmallCore.coefficient7
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x3 symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x3) Erdos23Certificate100H8SmallCore.autos7 auto, listAveragedTwo_eq]

def rawGroup8 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup8.group.evaluate B (degreePrunedRootSource B 4 0xb)

theorem coreGroup8 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup8 B = Erdos23Certificate100H8SmallCore.g8 B := by
  have auto := checkedAutos 4 0xb Erdos23Certificate100H8SmallCore.autos8 Erdos23Certificate100H8SmallCore.autOK8
  unfold rawGroup8 Erdos23Certificate100H8SmallGroup8.group Erdos23Certificate100H8SmallCore.g8 Erdos23Certificate100H8SmallCore.coefficient8
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup8 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate100H8SmallTags.models4) : rawGroup8 B = Erdos23Certificate100H8SmallCore.tg8 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models4 Erdos23Certificate100H8SmallTags.modelSeparation4
    source.tags source.recognized 0xb (by decide +kernel)
  have auto := checkedAutos 4 0xb Erdos23Certificate100H8SmallCore.autos8 Erdos23Certificate100H8SmallCore.autOK8
  rw [coreGroup8 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg8 Erdos23Certificate100H8SmallCore.g8
  trans fastOrbitBlock 25 B (matrix 4 0xb) (listAveragedTwo (matrix 4 0xb) Erdos23Certificate100H8SmallCore.coefficient8)
  · exact core_orbitGram 25 B (matrix 4 0xb) Erdos23Certificate100H8SmallCore.autos8 auto Erdos23Certificate100H8SmallCore.coefficient8
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xb symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xb) Erdos23Certificate100H8SmallCore.autos8 auto, listAveragedTwo_eq]

def rawGroup9 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup9.group.evaluate B (degreePrunedRootSource B 4 0xc)

theorem coreGroup9 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup9 B = Erdos23Certificate100H8SmallCore.g9 B := by
  have auto := checkedAutos 4 0xc Erdos23Certificate100H8SmallCore.autos9 Erdos23Certificate100H8SmallCore.autOK9
  unfold rawGroup9 Erdos23Certificate100H8SmallGroup9.group Erdos23Certificate100H8SmallCore.g9 Erdos23Certificate100H8SmallCore.coefficient9
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup9 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate100H8SmallTags.models4) : rawGroup9 B = Erdos23Certificate100H8SmallCore.tg9 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models4 Erdos23Certificate100H8SmallTags.modelSeparation4
    source.tags source.recognized 0xc (by decide +kernel)
  have auto := checkedAutos 4 0xc Erdos23Certificate100H8SmallCore.autos9 Erdos23Certificate100H8SmallCore.autOK9
  rw [coreGroup9 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg9 Erdos23Certificate100H8SmallCore.g9
  trans fastOrbitBlock 25 B (matrix 4 0xc) (listAveragedTwo (matrix 4 0xc) Erdos23Certificate100H8SmallCore.coefficient9)
  · exact core_orbitGram 25 B (matrix 4 0xc) Erdos23Certificate100H8SmallCore.autos9 auto Erdos23Certificate100H8SmallCore.coefficient9
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xc symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xc) Erdos23Certificate100H8SmallCore.autos9 auto, listAveragedTwo_eq]

def rawGroup10 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup10.group.evaluate B (degreePrunedRootSource B 4 0xd)

theorem coreGroup10 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup10 B = Erdos23Certificate100H8SmallCore.g10 B := by
  have auto := checkedAutos 4 0xd Erdos23Certificate100H8SmallCore.autos10 Erdos23Certificate100H8SmallCore.autOK10
  unfold rawGroup10 Erdos23Certificate100H8SmallGroup10.group Erdos23Certificate100H8SmallCore.g10 Erdos23Certificate100H8SmallCore.coefficient10
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup10 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate100H8SmallTags.models4) : rawGroup10 B = Erdos23Certificate100H8SmallCore.tg10 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models4 Erdos23Certificate100H8SmallTags.modelSeparation4
    source.tags source.recognized 0xd (by decide +kernel)
  have auto := checkedAutos 4 0xd Erdos23Certificate100H8SmallCore.autos10 Erdos23Certificate100H8SmallCore.autOK10
  rw [coreGroup10 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg10 Erdos23Certificate100H8SmallCore.g10
  trans fastOrbitBlock 25 B (matrix 4 0xd) (listAveragedTwo (matrix 4 0xd) Erdos23Certificate100H8SmallCore.coefficient10)
  · exact core_orbitGram 25 B (matrix 4 0xd) Erdos23Certificate100H8SmallCore.autos10 auto Erdos23Certificate100H8SmallCore.coefficient10
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0xd symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0xd) Erdos23Certificate100H8SmallCore.autos10 auto, listAveragedTwo_eq]

def rawGroup11 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup11.group.evaluate B (degreePrunedRootSource B 4 0x1e)

theorem coreGroup11 (B : AdjMatrix 8) (symm : Symmetric B) : rawGroup11 B = Erdos23Certificate100H8SmallCore.g11 B := by
  have auto := checkedAutos 4 0x1e Erdos23Certificate100H8SmallCore.autos11 Erdos23Certificate100H8SmallCore.autOK11
  unfold rawGroup11 Erdos23Certificate100H8SmallGroup11.group Erdos23Certificate100H8SmallCore.g11 Erdos23Certificate100H8SmallCore.coefficient11
  exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm _ auto

theorem tagGroup11 (B : AdjMatrix 8) (symm : Symmetric B)
    (source : RootTagSource B 4 Erdos23Certificate100H8SmallTags.models4) : rawGroup11 B = Erdos23Certificate100H8SmallCore.tg11 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models4 Erdos23Certificate100H8SmallTags.modelSeparation4
    source.tags source.recognized 0x1e (by decide +kernel)
  have auto := checkedAutos 4 0x1e Erdos23Certificate100H8SmallCore.autos11 Erdos23Certificate100H8SmallCore.autOK11
  rw [coreGroup11 B symm]
  unfold Erdos23Certificate100H8SmallCore.tg11 Erdos23Certificate100H8SmallCore.g11
  trans fastOrbitBlock 25 B (matrix 4 0x1e) (listAveragedTwo (matrix 4 0x1e) Erdos23Certificate100H8SmallCore.coefficient11)
  · exact core_orbitGram 25 B (matrix 4 0x1e) Erdos23Certificate100H8SmallCore.autos11 auto Erdos23Certificate100H8SmallCore.coefficient11
  · symm
    apply orbitGramRoots_tagged_eq (k := 4) 25 B 0x1e symm source.tags source.verified separate _ _
    funext a b
    rw [core_orbitCoeff (matrix 4 0x1e) Erdos23Certificate100H8SmallCore.autos11 auto, listAveragedTwo_eq]

def rawGroup12 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup12.group.evaluate B (degreePrunedRootSource B 5 0x0)

def rawGroup13 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup13.group.evaluate B (degreePrunedRootSource B 5 0x1)

def rawGroup14 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup14.group.evaluate B (degreePrunedRootSource B 5 0xb)

def rawGroup15 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup15.group.evaluate B (degreePrunedRootSource B 5 0xc)

def rawGroup16 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup16.group.evaluate B (degreePrunedRootSource B 5 0x4b)

def rawGroup17 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup17.group.evaluate B (degreePrunedRootSource B 5 0x4d)

def rawGroup18 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup18.group.evaluate B (degreePrunedRootSource B 5 0x5e)

def rawGroup19 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup19.group.evaluate B (degreePrunedRootSource B 5 0xde)

def rawGroup20 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup20.group.evaluate B (degreePrunedRootSource B 6 0x1)

def semanticRows20 : List (ℕ × PairScoredRow 25 6 100 100 0x1) := [
    (3560360796152871457824000, PairScoredRow.ofMoment 0x1 [(0x0, 18714), (0x1, -6355), (0x2, -6355), (0x4, 488), (0x5, -14508), (0x6, -14508), (0x8, 488), (0x9, -14508), (0xa, -14508), (0xc, 8673), (0xd, 9366), (0xe, 9366), (0x10, 488), (0x11, -14508), (0x12, -14508), (0x14, 8673), (0x15, 9366), (0x16, 9366), (0x18, 8673), (0x19, 9366), (0x1a, 9366), (0x1c, 30685), (0x1d, 9681), (0x1e, 9681), (0x20, 488), (0x21, -14508), (0x22, -14508), (0x24, 8673), (0x25, 9366), (0x26, 9366), (0x28, 8673), (0x29, 9366), (0x2a, 9366), (0x2c, 30685), (0x2d, 9681), (0x2e, 9681), (0x30, 8673), (0x31, 9366), (0x32, 9366), (0x34, 30685), (0x35, 9681), (0x36, 9681), (0x38, 30685), (0x39, 9681), (0x3a, 9681), (0x3c, -21010), (0x3d, -26669), (0x3e, -26669)])
  ]

theorem rowsOK20 : semanticRows20.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data20 := by
  simp only [semanticRows20, Erdos23Certificate100H8SmallCore.data20, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup20 (B : AdjMatrix 8) : rawGroup20 B = Erdos23Certificate100H8SmallCore.g20 B := by
  change (EvaluatedRootGroup.prunedPair 0x1 semanticRows20).evaluate B
    (degreePrunedRootSource B 6 0x1) = _
  exact core_pairScore 0x1 semanticRows20 B _ _ rowsOK20

theorem tagGroup20 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup20 B = Erdos23Certificate100H8SmallCore.tg20 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x1 (by decide +kernel)
  have auto := checkedAutos 6 0x1 Erdos23Certificate100H8SmallCore.autos20 Erdos23Certificate100H8SmallCore.autOK20
  rw [coreGroup20 B]
  unfold Erdos23Certificate100H8SmallCore.tg20 Erdos23Certificate100H8SmallCore.g20
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1 Erdos23Certificate100H8SmallCore.autos20 auto separate _).symm

def rawGroup21 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup21.group.evaluate B (degreePrunedRootSource B 6 0x3)

def semanticRows21 : List (ℕ × PairScoredRow 25 6 100 100 0x3) := [
    (12433044335594746026240000000000000, PairScoredRow.ofUpper 0x3),
    (6874477617287600369280000000000000, PairScoredRow.ofCut 0x3 0x39 0x40405440545455 0x0),
    (2872138183804768919040000, PairScoredRow.ofMoment 0x3 [(0x8, -5419), (0x9, -20180), (0xa, 26607), (0xc, 26607), (0xe, 19645), (0x10, 4383), (0x11, 16323), (0x12, -21521), (0x14, -21521), (0x16, -15890), (0x18, 2091), (0x19, 6993), (0x1a, -616), (0x1c, -616), (0x1e, -8961), (0x20, 1036), (0x21, 3857), (0x22, -5086), (0x24, -5086), (0x26, -3755), (0x28, 8848), (0x29, 29589), (0x2a, -2607), (0x2c, -2607), (0x2e, -37916), (0x30, -10939), (0x31, -36582), (0x32, 3223), (0x34, 3223), (0x36, 46876)]),
    (7429228768786838783616000, PairScoredRow.ofMoment 0x3 [(0x0, 5949), (0x1, 3515), (0x2, 6966), (0x4, 6966), (0x6, -31922), (0x8, -15481), (0x9, 552), (0xa, -12472), (0xc, -12472), (0xe, -21855), (0x10, -15481), (0x11, 552), (0x12, -12472), (0x14, -12472), (0x16, -21855), (0x18, 15187), (0x19, 23901), (0x1a, -7309), (0x1c, -7309), (0x1e, 21995), (0x20, -15481), (0x21, 552), (0x22, -12472), (0x24, -12472), (0x26, -21855), (0x28, 15187), (0x29, 23901), (0x2a, -7309), (0x2c, -7309), (0x2e, 21995), (0x30, 15187), (0x31, 23901), (0x32, -7309), (0x34, -7309), (0x36, 21995), (0x38, 26253), (0x39, -1060), (0x3a, -20966), (0x3c, -20966), (0x3e, 1702)])
  ]

theorem rowsOK21 : semanticRows21.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data21 := by
  simp only [semanticRows21, Erdos23Certificate100H8SmallCore.data21, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup21 (B : AdjMatrix 8) : rawGroup21 B = Erdos23Certificate100H8SmallCore.g21 B := by
  change (EvaluatedRootGroup.prunedPair 0x3 semanticRows21).evaluate B
    (degreePrunedRootSource B 6 0x3) = _
  exact core_pairScore 0x3 semanticRows21 B _ _ rowsOK21

theorem tagGroup21 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup21 B = Erdos23Certificate100H8SmallCore.tg21 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x3 (by decide +kernel)
  have auto := checkedAutos 6 0x3 Erdos23Certificate100H8SmallCore.autos21 Erdos23Certificate100H8SmallCore.autOK21
  rw [coreGroup21 B]
  unfold Erdos23Certificate100H8SmallCore.tg21 Erdos23Certificate100H8SmallCore.g21
  exact (core_taggedPairScore_eq B source.tags source.verified 0x3 Erdos23Certificate100H8SmallCore.autos21 auto separate _).symm

def rawGroup22 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup22.group.evaluate B (degreePrunedRootSource B 6 0xb)

def semanticRows22 : List (ℕ × PairScoredRow 25 6 100 100 0xb) := [
    (4061210206855813393536000, PairScoredRow.ofMoment 0xb [(0x0, 2719), (0x1, 2651), (0x2, 6598), (0x4, 6598), (0x6, -15058), (0x8, 6598), (0xa, -15058), (0xc, -15058), (0xe, 12101), (0x10, -12069), (0x11, -22530), (0x12, 16414), (0x14, 16414), (0x16, -2089), (0x18, 16414), (0x1a, -2089), (0x1c, -2089), (0x1e, 45917), (0x20, -12069), (0x21, -22530), (0x22, 16414), (0x24, 16414), (0x26, -2089), (0x28, 16414), (0x2a, -2089), (0x2c, -2089), (0x2e, 45917), (0x30, -7530), (0x31, 15620), (0x32, 3282), (0x34, 3282), (0x36, -21476), (0x38, 3282), (0x3a, -21476), (0x3c, -21476), (0x3e, -12076)]),
    (7129976286263118672384000, PairScoredRow.ofMoment 0xb [(0x0, 19857), (0x1, -12037), (0x2, 12444), (0x4, 12444), (0x6, -2539), (0x8, 12444), (0xa, -2539), (0xc, -2539), (0xe, 9542), (0x10, 8266), (0x11, -35019), (0x12, 17675), (0x14, 17675), (0x16, 8540), (0x18, 17675), (0x1a, 8540), (0x1c, 8540), (0x1e, 30709), (0x20, 8266), (0x21, -35019), (0x22, 17675), (0x24, 17675), (0x26, 8540), (0x28, 17675), (0x2a, 8540), (0x2c, 8540), (0x2e, 30709), (0x30, 14947), (0x31, 504), (0x32, 7709), (0x34, 7709), (0x36, -16295), (0x38, 7709), (0x3a, -16295), (0x3c, -16295), (0x3e, -30000)])
  ]

theorem rowsOK22 : semanticRows22.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data22 := by
  simp only [semanticRows22, Erdos23Certificate100H8SmallCore.data22, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup22 (B : AdjMatrix 8) : rawGroup22 B = Erdos23Certificate100H8SmallCore.g22 B := by
  change (EvaluatedRootGroup.prunedPair 0xb semanticRows22).evaluate B
    (degreePrunedRootSource B 6 0xb) = _
  exact core_pairScore 0xb semanticRows22 B _ _ rowsOK22

theorem tagGroup22 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup22 B = Erdos23Certificate100H8SmallCore.tg22 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xb (by decide +kernel)
  have auto := checkedAutos 6 0xb Erdos23Certificate100H8SmallCore.autos22 Erdos23Certificate100H8SmallCore.autOK22
  rw [coreGroup22 B]
  unfold Erdos23Certificate100H8SmallCore.tg22 Erdos23Certificate100H8SmallCore.g22
  exact (core_taggedPairScore_eq B source.tags source.verified 0xb Erdos23Certificate100H8SmallCore.autos22 auto separate _).symm

def rawGroup23 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup23.group.evaluate B (degreePrunedRootSource B 6 0xc)

def semanticRows23 : List (ℕ × PairScoredRow 25 6 100 100 0xc) := [
    (26258306170840835525280000000000000, PairScoredRow.ofCut 0xc 0x3c 0x8000e000f042f 0x0),
    (16095256794192375632448000, PairScoredRow.ofMoment 0xc [(0x13, -35355), (0x15, 35355), (0x1a, 35355), (0x1c, -35355), (0x23, 35355), (0x25, -35355), (0x2a, -35355), (0x2c, 35355)]),
    (12968144917022344840560000000000000, PairScoredRow.ofCut 0xc 0xa 0x113f103b103b0032 0x0),
    (35357770509977484632448000, PairScoredRow.ofMoment 0xc [(0x0, 13996), (0x1, 25410), (0x2, 25410), (0x3, 11215), (0x4, 25410), (0x5, 11215), (0x8, 25410), (0xa, 11215), (0xc, 11215), (0x10, 15675), (0x11, 7962), (0x12, 7962), (0x13, -16034), (0x14, 7962), (0x15, -16034), (0x18, 7962), (0x1a, -16034), (0x1c, -16034), (0x20, 15675), (0x21, 7962), (0x22, 7962), (0x23, -16034), (0x24, 7962), (0x25, -16034), (0x28, 7962), (0x2a, -16034), (0x2c, -16034), (0x30, -9808), (0x31, -22040), (0x32, -22040), (0x33, -20149), (0x34, -22040), (0x35, -20149), (0x38, -22040), (0x3a, -20149), (0x3c, -20149)]),
    (3427431765913751615712000, PairScoredRow.ofMoment 0xc [(0x1, -328), (0x2, -1147), (0x3, 16768), (0x4, 1147), (0x5, -9303), (0x8, 328), (0xa, 9303), (0xc, -16768), (0x11, 9938), (0x12, 34711), (0x13, 25262), (0x14, -34711), (0x15, -14016), (0x18, -9938), (0x1a, 14016), (0x1c, -25262), (0x21, 9938), (0x22, 34711), (0x23, 25262), (0x24, -34711), (0x25, -14016), (0x28, -9938), (0x2a, 14016), (0x2c, -25262), (0x31, 4829), (0x32, 16867), (0x33, -5971), (0x34, -16867), (0x35, 3313), (0x38, -4829), (0x3a, -3313), (0x3c, 5971)]),
    (4882079324889631595808000, PairScoredRow.ofMoment 0xc [(0x0, -17950), (0x1, 15718), (0x2, 15718), (0x3, 22414), (0x4, 15718), (0x5, 22414), (0x8, 15718), (0xa, 22414), (0xc, 22414), (0x10, 7507), (0x11, 3383), (0x12, 3383), (0x13, -8948), (0x14, 3383), (0x15, -8948), (0x18, 3383), (0x1a, -8948), (0x1c, -8948), (0x20, 7507), (0x21, 3383), (0x22, 3383), (0x23, -8948), (0x24, 3383), (0x25, -8948), (0x28, 3383), (0x2a, -8948), (0x2c, -8948), (0x30, -7582), (0x31, -37022), (0x32, -37022), (0x33, -8592), (0x34, -37022), (0x35, -8592), (0x38, -37022), (0x3a, -8592), (0x3c, -8592)]),
    (429324239200675142016000, PairScoredRow.ofMoment 0xc [(0x3, 26861), (0x5, -26861), (0xa, -26861), (0xc, 26861), (0x13, -11008), (0x15, 11008), (0x1a, 11008), (0x1c, -11008), (0x23, -11008), (0x25, 11008), (0x2a, 11008), (0x2c, -11008), (0x33, -39194), (0x35, 39194), (0x3a, 39194), (0x3c, -39194)]),
    (45458764589579866021728000, PairScoredRow.ofMoment 0xc [(0x1, 586), (0x2, -10106), (0x3, -11958), (0x4, 10106), (0x5, 13430), (0x8, -586), (0xa, -13430), (0xc, 11958), (0x11, 1551), (0x12, -26745), (0x13, -26113), (0x14, 26745), (0x15, 29327), (0x18, -1551), (0x1a, -29327), (0x1c, 26113), (0x21, 1551), (0x22, -26745), (0x23, -26113), (0x24, 26745), (0x25, 29327), (0x28, -1551), (0x2a, -29327), (0x2c, 26113), (0x31, -391), (0x32, 6744), (0x33, -2022), (0x34, -6744), (0x35, 2271), (0x38, 391), (0x3a, -2271), (0x3c, 2022)]),
    (16229151971996960680992000, PairScoredRow.ofMoment 0xc [(0x1, 1605), (0x2, 1192), (0x3, 24560), (0x4, -1192), (0x5, 3632), (0x8, -1605), (0xa, -3632), (0xc, -24560), (0x11, 24329), (0x12, 18060), (0x13, 23993), (0x14, -18060), (0x15, 3548), (0x18, -24329), (0x1a, -3548), (0x1c, -23993), (0x21, 24329), (0x22, 18060), (0x23, 23993), (0x24, -18060), (0x25, 3548), (0x28, -24329), (0x2a, -3548), (0x2c, -23993), (0x31, 29337), (0x32, 21777), (0x33, 5607), (0x34, -21777), (0x35, 829), (0x38, -29337), (0x3a, -829), (0x3c, -5607)])
  ]

theorem rowsOK23 : semanticRows23.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data23 := by
  simp only [semanticRows23, Erdos23Certificate100H8SmallCore.data23, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup23 (B : AdjMatrix 8) : rawGroup23 B = Erdos23Certificate100H8SmallCore.g23 B := by
  change (EvaluatedRootGroup.prunedPair 0xc semanticRows23).evaluate B
    (degreePrunedRootSource B 6 0xc) = _
  exact core_pairScore 0xc semanticRows23 B _ _ rowsOK23

theorem tagGroup23 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup23 B = Erdos23Certificate100H8SmallCore.tg23 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xc (by decide +kernel)
  have auto := checkedAutos 6 0xc Erdos23Certificate100H8SmallCore.autos23 Erdos23Certificate100H8SmallCore.autOK23
  rw [coreGroup23 B]
  unfold Erdos23Certificate100H8SmallCore.tg23 Erdos23Certificate100H8SmallCore.g23
  exact (core_taggedPairScore_eq B source.tags source.verified 0xc Erdos23Certificate100H8SmallCore.autos23 auto separate _).symm

def rawGroup24 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup24.group.evaluate B (degreePrunedRootSource B 6 0xd)

def semanticRows24 : List (ℕ × PairScoredRow 25 6 100 100 0xd) := [
    (23744327020983794332800000, PairScoredRow.ofMoment 0xd [(0x1, 11508), (0x2, -11508), (0x4, 3678), (0x5, -7456), (0x8, -3678), (0xa, 7456), (0x11, -11820), (0x12, 11820), (0x14, -29910), (0x15, -29960), (0x18, 29910), (0x1a, 29960), (0x21, -11820), (0x22, 11820), (0x24, -29910), (0x25, -29960), (0x28, 29910), (0x2a, 29960), (0x31, 1274), (0x32, -1274), (0x34, -7655), (0x35, 29571), (0x38, 7655), (0x3a, -29571)]),
    (17700330958370359592832000, PairScoredRow.ofMoment 0xd [(0x0, -48528), (0x1, -23649), (0x2, -23649), (0x4, -20435), (0x5, -1983), (0x8, -20435), (0xa, -1983), (0xc, -7884), (0x10, -10445), (0x11, 5127), (0x12, 5127), (0x14, -5321), (0x15, 12606), (0x18, -5321), (0x1a, 12606), (0x1c, -1210), (0x20, -10445), (0x21, 5127), (0x22, 5127), (0x24, -5321), (0x25, 12606), (0x28, -5321), (0x2a, 12606), (0x2c, -1210), (0x30, -5913), (0x31, 12428), (0x32, 12428), (0x34, 1732), (0x35, 36841), (0x38, 1732), (0x3a, 36841), (0x3c, 38492)]),
    (4514456625989426468352000, PairScoredRow.ofMoment 0xd [(0x1, -32961), (0x2, 32961), (0x4, -8378), (0x5, -23523), (0x8, 8378), (0xa, 23523), (0x11, -3114), (0x12, 3114), (0x14, 8011), (0x15, 315), (0x18, -8011), (0x1a, -315), (0x21, -3114), (0x22, 3114), (0x24, 8011), (0x25, 315), (0x28, -8011), (0x2a, -315), (0x31, -29145), (0x32, 29145), (0x34, -2198), (0x35, -47831), (0x38, 2198), (0x3a, 47831)]),
    (17858904165333203220864000, PairScoredRow.ofMoment 0xd [(0x1, 25179), (0x2, -25179), (0x4, 6261), (0x5, 19827), (0x8, -6261), (0xa, -19827), (0x11, 3850), (0x12, -3850), (0x14, -23740), (0x15, -10387), (0x18, 23740), (0x1a, 10387), (0x21, 3850), (0x22, -3850), (0x24, -23740), (0x25, -10387), (0x28, 23740), (0x2a, 10387), (0x31, 21687), (0x32, -21687), (0x34, 6542), (0x35, 45255), (0x38, -6542), (0x3a, -45255)])
  ]

theorem rowsOK24 : semanticRows24.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data24 := by
  simp only [semanticRows24, Erdos23Certificate100H8SmallCore.data24, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup24 (B : AdjMatrix 8) : rawGroup24 B = Erdos23Certificate100H8SmallCore.g24 B := by
  change (EvaluatedRootGroup.prunedPair 0xd semanticRows24).evaluate B
    (degreePrunedRootSource B 6 0xd) = _
  exact core_pairScore 0xd semanticRows24 B _ _ rowsOK24

theorem tagGroup24 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup24 B = Erdos23Certificate100H8SmallCore.tg24 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xd (by decide +kernel)
  have auto := checkedAutos 6 0xd Erdos23Certificate100H8SmallCore.autos24 Erdos23Certificate100H8SmallCore.autOK24
  rw [coreGroup24 B]
  unfold Erdos23Certificate100H8SmallCore.tg24 Erdos23Certificate100H8SmallCore.g24
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd Erdos23Certificate100H8SmallCore.autos24 auto separate _).symm

def rawGroup25 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup25.group.evaluate B (degreePrunedRootSource B 6 0x1e)

def semanticRows25 : List (ℕ × PairScoredRow 25 6 100 100 0x1e) := [
    (29838398793353949839040000000000000, PairScoredRow.ofUpper 0x1e),
    (12334035944299942192320000, PairScoredRow.ofMoment 0x1e [(0x1, -33067), (0x2, 33067), (0x4, 6232), (0x8, -6232), (0x11, -39678), (0x12, 39678), (0x14, 7478), (0x18, -7478), (0x21, -39678), (0x22, 39678), (0x24, 7478), (0x28, -7478), (0x31, -24216), (0x32, 24216), (0x34, 4564), (0x38, -4564)])
  ]

theorem rowsOK25 : semanticRows25.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data25 := by
  simp only [semanticRows25, Erdos23Certificate100H8SmallCore.data25, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup25 (B : AdjMatrix 8) : rawGroup25 B = Erdos23Certificate100H8SmallCore.g25 B := by
  change (EvaluatedRootGroup.prunedPair 0x1e semanticRows25).evaluate B
    (degreePrunedRootSource B 6 0x1e) = _
  exact core_pairScore 0x1e semanticRows25 B _ _ rowsOK25

theorem tagGroup25 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup25 B = Erdos23Certificate100H8SmallCore.tg25 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x1e (by decide +kernel)
  have auto := checkedAutos 6 0x1e Erdos23Certificate100H8SmallCore.autos25 Erdos23Certificate100H8SmallCore.autOK25
  rw [coreGroup25 B]
  unfold Erdos23Certificate100H8SmallCore.tg25 Erdos23Certificate100H8SmallCore.g25
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1e Erdos23Certificate100H8SmallCore.autos25 auto separate _).symm

def rawGroup26 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup26.group.evaluate B (degreePrunedRootSource B 6 0x4b)

def semanticRows26 : List (ℕ × PairScoredRow 25 6 100 100 0x4b) := [
    (5055187855025479469760000000000000, PairScoredRow.ofUpper 0x4b),
    (3670077640186087986240000, PairScoredRow.ofMoment 0x4b [(0x0, 18007), (0x1, -26448), (0x2, 17203), (0x4, 17203), (0x6, -1633), (0x8, 17203), (0xa, -1633), (0xc, -1633), (0xe, -16302), (0x10, 17203), (0x12, -1633), (0x14, -1633), (0x16, -16302), (0x18, -1633), (0x1a, -16302), (0x1c, -16302), (0x1e, 3646), (0x20, 65059), (0x21, -16822), (0x22, 20587), (0x24, 20587), (0x26, 2516), (0x28, 20587), (0x2a, 2516), (0x2c, 2516), (0x2e, -8618), (0x30, 20587), (0x32, 2516), (0x34, 2516), (0x36, -8618), (0x38, 2516), (0x3a, -8618), (0x3c, -8618), (0x3e, 12413)])
  ]

theorem rowsOK26 : semanticRows26.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data26 := by
  simp only [semanticRows26, Erdos23Certificate100H8SmallCore.data26, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup26 (B : AdjMatrix 8) : rawGroup26 B = Erdos23Certificate100H8SmallCore.g26 B := by
  change (EvaluatedRootGroup.prunedPair 0x4b semanticRows26).evaluate B
    (degreePrunedRootSource B 6 0x4b) = _
  exact core_pairScore 0x4b semanticRows26 B _ _ rowsOK26

theorem tagGroup26 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup26 B = Erdos23Certificate100H8SmallCore.tg26 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4b (by decide +kernel)
  have auto := checkedAutos 6 0x4b Erdos23Certificate100H8SmallCore.autos26 Erdos23Certificate100H8SmallCore.autOK26
  rw [coreGroup26 B]
  unfold Erdos23Certificate100H8SmallCore.tg26 Erdos23Certificate100H8SmallCore.g26
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4b Erdos23Certificate100H8SmallCore.autos26 auto separate _).symm

def rawGroup27 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup27.group.evaluate B (degreePrunedRootSource B 6 0x4c)

def semanticRows27 : List (ℕ × PairScoredRow 25 6 100 100 0x4c) := [
    (88563536251377838801920000000000000, PairScoredRow.ofUpper 0x4c),
    (64343032736532028395840000000000000, PairScoredRow.ofCut 0x4c 0x3 0x1515153115111110 0x0),
    (57382844557295742363648000, PairScoredRow.ofMoment 0x4c [(0x2, 10675), (0x3, 13053), (0x4, -10675), (0x5, -13053), (0xa, 26220), (0xc, -26220), (0x12, 26220), (0x14, -26220), (0x1a, -39317), (0x1c, 39317), (0x22, -564), (0x23, -12514), (0x24, 564), (0x25, 12514), (0x2a, 28144), (0x2c, -28144), (0x32, 28144), (0x34, -28144), (0x3a, -7334), (0x3c, 7334)]),
    (12161842512210907306560000000000000, PairScoredRow.ofCut 0x4c 0x1a 0x1011113f00101032 0x0),
    (38756270174891204783232000, PairScoredRow.ofMoment 0x4c [(0x0, -20217), (0x1, -3822), (0x2, -5734), (0x3, 15689), (0x4, -5734), (0x5, 15689), (0x8, -28200), (0xa, -19846), (0xc, -19846), (0x10, -28200), (0x12, -19846), (0x14, -19846), (0x18, -23277), (0x1a, -12759), (0x1c, -12759), (0x20, 12653), (0x21, 8162), (0x22, -11295), (0x23, 36976), (0x24, -11295), (0x25, 36976), (0x28, 19769), (0x2a, 14433), (0x2c, 14433), (0x30, 19769), (0x32, 14433), (0x34, 14433), (0x38, -6167), (0x3a, -7609), (0x3c, -7609)]),
    (52635479887636645728960000000000000, PairScoredRow.ofCut 0x4c 0x3c 0xa0004042f 0x0),
    (8338257627751844610048000, PairScoredRow.ofMoment 0x4c [(0x2, 1595), (0x3, -3523), (0x4, -1595), (0x5, 3523), (0xa, -28002), (0xc, 28002), (0x12, -28002), (0x14, 28002), (0x1a, 21621), (0x1c, -21621), (0x22, -18404), (0x23, -5597), (0x24, 18404), (0x25, 5597), (0x2a, -29806), (0x2c, 29806), (0x32, -29806), (0x34, 29806), (0x3a, 28328), (0x3c, -28328)]),
    (21114634115212302905856000, PairScoredRow.ofMoment 0x4c [(0x2, -10317), (0x3, -1808), (0x4, 10317), (0x5, 1808), (0xa, 6914), (0xc, -6914), (0x12, 6914), (0x14, -6914), (0x1a, -52718), (0x1c, 52718), (0x22, -28555), (0x23, -22567), (0x24, 28555), (0x25, 22567), (0x2a, 10536), (0x2c, -10536), (0x32, 10536), (0x34, -10536), (0x3a, -21654), (0x3c, 21654)])
  ]

theorem rowsOK27 : semanticRows27.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data27 := by
  simp only [semanticRows27, Erdos23Certificate100H8SmallCore.data27, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup27 (B : AdjMatrix 8) : rawGroup27 B = Erdos23Certificate100H8SmallCore.g27 B := by
  change (EvaluatedRootGroup.prunedPair 0x4c semanticRows27).evaluate B
    (degreePrunedRootSource B 6 0x4c) = _
  exact core_pairScore 0x4c semanticRows27 B _ _ rowsOK27

theorem tagGroup27 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup27 B = Erdos23Certificate100H8SmallCore.tg27 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4c (by decide +kernel)
  have auto := checkedAutos 6 0x4c Erdos23Certificate100H8SmallCore.autos27 Erdos23Certificate100H8SmallCore.autOK27
  rw [coreGroup27 B]
  unfold Erdos23Certificate100H8SmallCore.tg27 Erdos23Certificate100H8SmallCore.g27
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4c Erdos23Certificate100H8SmallCore.autos27 auto separate _).symm

def rawGroup28 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup28.group.evaluate B (degreePrunedRootSource B 6 0x4d)

def semanticRows28 : List (ℕ × PairScoredRow 25 6 100 100 0x4d) := [
    (36721188396072870560640000000000000, PairScoredRow.ofCut 0x4d 0x3e 0x200010127 0x0),
    (21922594610543110116864000, PairScoredRow.ofMoment 0x4d [(0x0, -28077), (0x1, -17075), (0x2, -4841), (0x4, -6283), (0x5, -12921), (0x8, -24944), (0xa, -7453), (0xc, -4977), (0x10, -24944), (0x12, -7453), (0x14, -4977), (0x18, 7554), (0x1a, 12699), (0x1c, 27417), (0x20, -14269), (0x21, -15176), (0x22, -2306), (0x24, 732), (0x25, 17511), (0x28, 18703), (0x2a, 39979), (0x2c, 21132), (0x30, 18703), (0x32, 39979), (0x34, 21132), (0x38, -3767), (0x3a, 27649), (0x3c, -907)]),
    (46248521401626703036416000, PairScoredRow.ofMoment 0x4d [(0x0, -13114), (0x1, -38039), (0x2, 4923), (0x4, 9225), (0x5, -19591), (0x8, 13659), (0xa, 30337), (0xc, -1925), (0x10, 13659), (0x12, 30337), (0x14, -1925), (0x18, -16842), (0x1a, 3593), (0x1c, -7310), (0x20, 17130), (0x21, -14273), (0x22, 26593), (0x24, 20704), (0x25, -21421), (0x28, -9322), (0x2a, -895), (0x2c, -11542), (0x30, -9322), (0x32, -895), (0x34, -11542), (0x38, -61), (0x3a, 16836), (0x3c, 49996)])
  ]

theorem rowsOK28 : semanticRows28.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data28 := by
  simp only [semanticRows28, Erdos23Certificate100H8SmallCore.data28, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup28 (B : AdjMatrix 8) : rawGroup28 B = Erdos23Certificate100H8SmallCore.g28 B := by
  change (EvaluatedRootGroup.prunedPair 0x4d semanticRows28).evaluate B
    (degreePrunedRootSource B 6 0x4d) = _
  exact core_pairScore 0x4d semanticRows28 B _ _ rowsOK28

theorem tagGroup28 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup28 B = Erdos23Certificate100H8SmallCore.tg28 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4d (by decide +kernel)
  have auto := checkedAutos 6 0x4d Erdos23Certificate100H8SmallCore.autos28 Erdos23Certificate100H8SmallCore.autOK28
  rw [coreGroup28 B]
  unfold Erdos23Certificate100H8SmallCore.tg28 Erdos23Certificate100H8SmallCore.g28
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4d Erdos23Certificate100H8SmallCore.autos28 auto separate _).symm

def rawGroup29 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup29.group.evaluate B (degreePrunedRootSource B 6 0x56)

def semanticRows29 : List (ℕ × PairScoredRow 25 6 100 100 0x56) := [
    (168281644031458322238720000000000000, PairScoredRow.ofLower 0x56),
    (3812429522834514844416000, PairScoredRow.ofMoment 0x56 [(0x0, 34406), (0x1, -4952), (0x2, -4952), (0x3, -3090), (0x4, 34710), (0x8, 34747), (0x9, -4656), (0xc, -12869), (0x10, 34747), (0x12, -4656), (0x14, -12869), (0x18, 3252), (0x1c, -20851), (0x20, 17175), (0x21, 23562), (0x22, 23562), (0x23, -22777), (0x24, -31257), (0x28, 7914), (0x29, -4569), (0x2c, -15787), (0x30, 7914), (0x32, -4569), (0x34, -15787), (0x38, -26559), (0x3c, -6809)]),
    (4688017266104575603200000, PairScoredRow.ofMoment 0x56 [(0x0, -16409), (0x1, -1009), (0x2, -1009), (0x3, 10047), (0x4, -577), (0x8, -28183), (0x9, -27235), (0xc, 29777), (0x10, -28183), (0x12, -27235), (0x14, 29777), (0x18, 12030), (0x1c, 5220), (0x20, 14824), (0x21, 6825), (0x22, 6825), (0x23, 10964), (0x24, 8488), (0x28, -23950), (0x29, 12240), (0x2c, 33573), (0x30, -23950), (0x32, 12240), (0x34, 33573), (0x38, 2353), (0x3c, -19958)]),
    (3570284753436146296320000, PairScoredRow.ofMoment 0x56 [(0x0, -6072), (0x1, -11629), (0x2, -11629), (0x3, -33854), (0x4, 21126), (0x8, 6495), (0x9, 12972), (0xc, -8254), (0x10, 6495), (0x12, 12972), (0x14, -8254), (0x18, 14540), (0x1c, -24874), (0x20, 8645), (0x21, -1329), (0x22, -1329), (0x23, 11752), (0x24, -19452), (0x28, 1446), (0x29, -29798), (0x2c, 3975), (0x30, 1446), (0x32, -29798), (0x34, 3975), (0x38, -2428), (0x3c, 65580)])
  ]

theorem rowsOK29 : semanticRows29.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data29 := by
  simp only [semanticRows29, Erdos23Certificate100H8SmallCore.data29, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup29 (B : AdjMatrix 8) : rawGroup29 B = Erdos23Certificate100H8SmallCore.g29 B := by
  change (EvaluatedRootGroup.prunedPair 0x56 semanticRows29).evaluate B
    (degreePrunedRootSource B 6 0x56) = _
  exact core_pairScore 0x56 semanticRows29 B _ _ rowsOK29

theorem tagGroup29 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup29 B = Erdos23Certificate100H8SmallCore.tg29 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x56 (by decide +kernel)
  have auto := checkedAutos 6 0x56 Erdos23Certificate100H8SmallCore.autos29 Erdos23Certificate100H8SmallCore.autOK29
  rw [coreGroup29 B]
  unfold Erdos23Certificate100H8SmallCore.tg29 Erdos23Certificate100H8SmallCore.g29
  exact (core_taggedPairScore_eq B source.tags source.verified 0x56 Erdos23Certificate100H8SmallCore.autos29 auto separate _).symm

def rawGroup30 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup30.group.evaluate B (degreePrunedRootSource B 6 0xde)

def semanticRows30 : List (ℕ × PairScoredRow 25 6 100 100 0xde) := [
    (3797722169144294751360000000000000, PairScoredRow.ofUpper 0xde),
    (31461868825154526084480000000000000, PairScoredRow.ofCut 0xde 0x23 0x1000000011111111 0x0),
    (19649562070244094527616000, PairScoredRow.ofMoment 0xde [(0x4, 33067), (0x8, -37630), (0xc, -4577), (0x10, 4563), (0x14, 37747), (0x18, -33169), (0x24, 32195), (0x28, -36638), (0x2c, -4559), (0x30, 4443), (0x34, 37593), (0x38, -33034)]),
    (3137418450673648694784000, PairScoredRow.ofMoment 0xde [(0x0, -10250), (0x1, -29020), (0x2, -29020), (0x3, -48949), (0x4, 7364), (0x8, 7364), (0xc, 4584), (0x10, 7364), (0x14, 4584), (0x18, 4584), (0x1c, 43689), (0x20, 10145), (0x21, 3351), (0x22, 3351), (0x23, -4471), (0x24, 25365), (0x28, 25365), (0x2c, 15907), (0x30, 25365), (0x34, 15907), (0x38, 15907), (0x3c, 29078)]),
    (973380407035820015232000, PairScoredRow.ofMoment 0xde [(0x1, -52118), (0x2, 52118), (0x21, -47788), (0x22, 47788)]),
    (4624983833316680655360000, PairScoredRow.ofMoment 0xde [(0x0, 16764), (0x1, 10657), (0x2, 10657), (0x3, 33394), (0x4, 1363), (0x8, 1363), (0xc, 28384), (0x10, 1363), (0x14, 28384), (0x18, 28384), (0x1c, -3900), (0x20, -12443), (0x21, -2908), (0x22, -2908), (0x23, -33655), (0x24, -36524), (0x28, -36524), (0x2c, -443), (0x30, -36524), (0x34, -443), (0x38, -443), (0x3c, -25137)])
  ]

theorem rowsOK30 : semanticRows30.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data30 := by
  simp only [semanticRows30, Erdos23Certificate100H8SmallCore.data30, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup30 (B : AdjMatrix 8) : rawGroup30 B = Erdos23Certificate100H8SmallCore.g30 B := by
  change (EvaluatedRootGroup.prunedPair 0xde semanticRows30).evaluate B
    (degreePrunedRootSource B 6 0xde) = _
  exact core_pairScore 0xde semanticRows30 B _ _ rowsOK30

theorem tagGroup30 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup30 B = Erdos23Certificate100H8SmallCore.tg30 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xde (by decide +kernel)
  have auto := checkedAutos 6 0xde Erdos23Certificate100H8SmallCore.autos30 Erdos23Certificate100H8SmallCore.autOK30
  rw [coreGroup30 B]
  unfold Erdos23Certificate100H8SmallCore.tg30 Erdos23Certificate100H8SmallCore.g30
  exact (core_taggedPairScore_eq B source.tags source.verified 0xde Erdos23Certificate100H8SmallCore.autos30 auto separate _).symm

def rawGroup31 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup31.group.evaluate B (degreePrunedRootSource B 6 0xec)

def semanticRows31 : List (ℕ × PairScoredRow 25 6 100 100 0xec) := [
    (25729678934947288898150400, PairScoredRow.ofMoment 0xec [(0x1, -33356), (0x2, 11), (0x3, -22802), (0x4, -20626), (0x5, -36914), (0x8, 33363), (0xa, 22821), (0x10, 20609), (0x14, -12), (0x18, 36906), (0x21, -4658), (0x22, 1), (0x23, -20685), (0x24, -2880), (0x25, -33486), (0x28, 4659), (0x2a, 20702), (0x30, 2878), (0x34, -11), (0x38, 33480)]),
    (7046083423209614724864000, PairScoredRow.ofMoment 0xec [(0x1, 15360), (0x2, 6053), (0x3, -9499), (0x4, -30905), (0x5, 6896), (0x8, -25153), (0xa, 8473), (0x10, 34646), (0x14, -1659), (0x18, -4211), (0x21, 9507), (0x22, 3746), (0x23, 46598), (0x24, -19129), (0x25, -33830), (0x28, -15569), (0x2a, -41567), (0x30, 21445), (0x34, 8141), (0x38, 20658)])
  ]

theorem rowsOK31 : semanticRows31.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data31 := by
  simp only [semanticRows31, Erdos23Certificate100H8SmallCore.data31, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup31 (B : AdjMatrix 8) : rawGroup31 B = Erdos23Certificate100H8SmallCore.g31 B := by
  change (EvaluatedRootGroup.prunedPair 0xec semanticRows31).evaluate B
    (degreePrunedRootSource B 6 0xec) = _
  exact core_pairScore 0xec semanticRows31 B _ _ rowsOK31

theorem tagGroup31 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup31 B = Erdos23Certificate100H8SmallCore.tg31 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xec (by decide +kernel)
  have auto := checkedAutos 6 0xec Erdos23Certificate100H8SmallCore.autos31 Erdos23Certificate100H8SmallCore.autOK31
  rw [coreGroup31 B]
  unfold Erdos23Certificate100H8SmallCore.tg31 Erdos23Certificate100H8SmallCore.g31
  exact (core_taggedPairScore_eq B source.tags source.verified 0xec Erdos23Certificate100H8SmallCore.autos31 auto separate _).symm

def rawGroup32 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup32.group.evaluate B (degreePrunedRootSource B 6 0x44c)

def semanticRows32 : List (ℕ × PairScoredRow 25 6 100 100 0x44c) := [
    (11206135169376389383680000000000000, PairScoredRow.ofCut 0x44c 0x3 0x1515151115111110 0x0),
    (40276983602594550651840000000000000, PairScoredRow.ofCut 0x44c 0x3a 0x1010101010103a 0x0),
    (10106455896928273994496000, PairScoredRow.ofMoment 0x44c [(0x2, -15569), (0x3, -28520), (0x4, 15569), (0x5, 28520), (0xa, 18609), (0xc, -18609), (0x12, 18609), (0x14, -18609), (0x1a, -1605), (0x1c, 1605), (0x22, 18609), (0x24, -18609), (0x2a, -1605), (0x2c, 1605), (0x32, -1605), (0x34, 1605), (0x3a, -53829), (0x3c, 53829)]),
    (3956334586246516142592000, PairScoredRow.ofMoment 0x44c [(0x2, -9232), (0x3, -23681), (0x4, 9232), (0x5, 23681), (0xa, -31543), (0xc, 31543), (0x12, -31543), (0x14, 31543), (0x1a, -4156), (0x1c, 4156), (0x22, -31543), (0x24, 31543), (0x2a, -4156), (0x2c, 4156), (0x32, -4156), (0x34, 4156), (0x3a, 36295), (0x3c, -36295)]),
    (8655751007779166299008000, PairScoredRow.ofMoment 0x44c [(0x0, -35118), (0x1, 176), (0x2, -25516), (0x3, -4496), (0x4, -25516), (0x5, -4496), (0x8, -17246), (0xa, -8905), (0xc, -8905), (0x10, -17246), (0x12, -8905), (0x14, -8905), (0x18, -5622), (0x1a, 16629), (0x1c, 16629), (0x20, -17246), (0x22, -8905), (0x24, -8905), (0x28, -5622), (0x2a, 16629), (0x2c, 16629), (0x30, -5622), (0x32, 16629), (0x34, 16629), (0x38, 40565), (0x3a, 36446), (0x3c, 36446)]),
    (17427770835615286933248000, PairScoredRow.ofMoment 0x44c [(0x0, -35159), (0x1, 35616), (0x2, -10136), (0x3, 36597), (0x4, -10136), (0x5, 36597), (0x8, -15065), (0xa, -21463), (0xc, -21463), (0x10, -15065), (0x12, -21463), (0x14, -21463), (0x18, -14697), (0x1a, -6699), (0x1c, -6699), (0x20, -15065), (0x22, -21463), (0x24, -21463), (0x28, -14697), (0x2a, -6699), (0x2c, -6699), (0x30, -14697), (0x32, -6699), (0x34, -6699), (0x38, -15120), (0x3a, -3211), (0x3c, -3211)]),
    (10526020058960938401408000, PairScoredRow.ofMoment 0x44c [(0x0, -6727), (0x1, -14100), (0x2, 26650), (0x3, 7494), (0x4, 26650), (0x5, 7494), (0x8, -34573), (0xa, 2979), (0xc, 2979), (0x10, -34573), (0x12, 2979), (0x14, 2979), (0x18, -17158), (0x1a, 21353), (0x1c, 21353), (0x20, -34573), (0x22, 2979), (0x24, 2979), (0x28, -17158), (0x2a, 21353), (0x2c, 21353), (0x30, -17158), (0x32, 21353), (0x34, 21353), (0x38, 10005), (0x3a, -20798), (0x3c, -20798)])
  ]

theorem rowsOK32 : semanticRows32.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data32 := by
  simp only [semanticRows32, Erdos23Certificate100H8SmallCore.data32, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup32 (B : AdjMatrix 8) : rawGroup32 B = Erdos23Certificate100H8SmallCore.g32 B := by
  change (EvaluatedRootGroup.prunedPair 0x44c semanticRows32).evaluate B
    (degreePrunedRootSource B 6 0x44c) = _
  exact core_pairScore 0x44c semanticRows32 B _ _ rowsOK32

theorem tagGroup32 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup32 B = Erdos23Certificate100H8SmallCore.tg32 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x44c (by decide +kernel)
  have auto := checkedAutos 6 0x44c Erdos23Certificate100H8SmallCore.autos32 Erdos23Certificate100H8SmallCore.autOK32
  rw [coreGroup32 B]
  unfold Erdos23Certificate100H8SmallCore.tg32 Erdos23Certificate100H8SmallCore.g32
  exact (core_taggedPairScore_eq B source.tags source.verified 0x44c Erdos23Certificate100H8SmallCore.autos32 auto separate _).symm

def rawGroup33 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup33.group.evaluate B (degreePrunedRootSource B 6 0x454)

def semanticRows33 : List (ℕ × PairScoredRow 25 6 100 100 0x454) := [
    (25986573397123403137920000000000000, PairScoredRow.ofLower 0x454),
    (14445472410414378127872000, PairScoredRow.ofMoment 0x454 [(0x1, 13555), (0x2, -13555), (0x4, -5000), (0x5, 19941), (0x8, -5000), (0x9, 19941), (0xc, 5408), (0xd, 50152), (0x10, 5000), (0x12, -19941), (0x1c, -26706), (0x20, 5000), (0x22, -19941), (0x2c, -26706), (0x30, -5408), (0x32, -50152), (0x34, 26706), (0x38, 26706)]),
    (15682201335257078692224000, PairScoredRow.ofMoment 0x454 [(0x1, 36989), (0x2, -36989), (0x4, -3153), (0x5, 1122), (0x8, -3153), (0x9, 1122), (0xc, 9999), (0xd, 31956), (0x10, 3153), (0x12, -1122), (0x1c, -35272), (0x20, 3153), (0x22, -1122), (0x2c, -35272), (0x30, -9999), (0x32, -31956), (0x34, 35272), (0x38, 35272)]),
    (11219781142859939850816000, PairScoredRow.ofMoment 0x454 [(0x0, 20758), (0x1, 11253), (0x2, 11253), (0x3, 49776), (0x4, -2037), (0x5, 12910), (0x8, -2037), (0x9, 12910), (0xc, -9780), (0xd, -38401), (0x10, -2037), (0x12, 12910), (0x14, -12271), (0x18, -12271), (0x1c, -23947), (0x20, -2037), (0x22, 12910), (0x24, -12271), (0x28, -12271), (0x2c, -23947), (0x30, -9780), (0x32, -38401), (0x34, -23947), (0x38, -23947), (0x3c, 10875)])
  ]

theorem rowsOK33 : semanticRows33.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data33 := by
  simp only [semanticRows33, Erdos23Certificate100H8SmallCore.data33, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup33 (B : AdjMatrix 8) : rawGroup33 B = Erdos23Certificate100H8SmallCore.g33 B := by
  change (EvaluatedRootGroup.prunedPair 0x454 semanticRows33).evaluate B
    (degreePrunedRootSource B 6 0x454) = _
  exact core_pairScore 0x454 semanticRows33 B _ _ rowsOK33

theorem tagGroup33 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup33 B = Erdos23Certificate100H8SmallCore.tg33 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x454 (by decide +kernel)
  have auto := checkedAutos 6 0x454 Erdos23Certificate100H8SmallCore.autos33 Erdos23Certificate100H8SmallCore.autOK33
  rw [coreGroup33 B]
  unfold Erdos23Certificate100H8SmallCore.tg33 Erdos23Certificate100H8SmallCore.g33
  exact (core_taggedPairScore_eq B source.tags source.verified 0x454 Erdos23Certificate100H8SmallCore.autos33 auto separate _).symm

def rawGroup34 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup34.group.evaluate B (degreePrunedRootSource B 6 0x455)

def semanticRows34 : List (ℕ × PairScoredRow 25 6 100 100 0x455) := [
    (25067126206989719788320000000000000, PairScoredRow.ofCut 0x455 0x3 0x1115111111113110 0x0)
  ]

theorem rowsOK34 : semanticRows34.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data34 := by
  simp only [semanticRows34, Erdos23Certificate100H8SmallCore.data34, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup34 (B : AdjMatrix 8) : rawGroup34 B = Erdos23Certificate100H8SmallCore.g34 B := by
  change (EvaluatedRootGroup.prunedPair 0x455 semanticRows34).evaluate B
    (degreePrunedRootSource B 6 0x455) = _
  exact core_pairScore 0x455 semanticRows34 B _ _ rowsOK34

theorem tagGroup34 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup34 B = Erdos23Certificate100H8SmallCore.tg34 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x455 (by decide +kernel)
  have auto := checkedAutos 6 0x455 Erdos23Certificate100H8SmallCore.autos34 Erdos23Certificate100H8SmallCore.autOK34
  rw [coreGroup34 B]
  unfold Erdos23Certificate100H8SmallCore.tg34 Erdos23Certificate100H8SmallCore.g34
  exact (core_taggedPairScore_eq B source.tags source.verified 0x455 Erdos23Certificate100H8SmallCore.autos34 auto separate _).symm

def rawGroup35 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup35.group.evaluate B (degreePrunedRootSource B 6 0x456)

def semanticRows35 : List (ℕ × PairScoredRow 25 6 100 100 0x456) := [
    (3560195389727386206720000000000000, PairScoredRow.ofLower 0x456),
    (10776058609911715524096000, PairScoredRow.ofMoment 0x456 [(0x10, 38213), (0x12, 28510), (0x14, 20906), (0x18, 19288), (0x1c, 43793), (0x20, -38213), (0x22, -28510), (0x24, -20906), (0x28, -19288), (0x2c, -43793)]),
    (12635630560272101614848000, PairScoredRow.ofMoment 0x456 [(0x0, -29728), (0x1, -31477), (0x2, -16540), (0x3, -561), (0x4, -18394), (0x8, 18930), (0x9, 18130), (0xc, -12264), (0x10, -8159), (0x12, 18724), (0x14, -32919), (0x18, 8279), (0x1c, -3801), (0x20, -8159), (0x22, 18724), (0x24, -32919), (0x28, 8279), (0x2c, -3801), (0x30, -4631), (0x32, 2538), (0x34, -15944), (0x38, 13551), (0x3c, 55158)]),
    (17954775247113670775040000, PairScoredRow.ofMoment 0x456 [(0x0, -13242), (0x1, -15128), (0x2, -10170), (0x3, -12410), (0x4, 6958), (0x8, 16403), (0x9, 15734), (0xc, 18891), (0x10, 5017), (0x12, 20317), (0x14, -25594), (0x18, 143), (0x1c, -20862), (0x20, 5017), (0x22, 20317), (0x24, -25594), (0x28, 143), (0x2c, -20862), (0x30, -13442), (0x32, -40995), (0x34, 9940), (0x38, 9715), (0x3c, 57494)])
  ]

theorem rowsOK35 : semanticRows35.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data35 := by
  simp only [semanticRows35, Erdos23Certificate100H8SmallCore.data35, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup35 (B : AdjMatrix 8) : rawGroup35 B = Erdos23Certificate100H8SmallCore.g35 B := by
  change (EvaluatedRootGroup.prunedPair 0x456 semanticRows35).evaluate B
    (degreePrunedRootSource B 6 0x456) = _
  exact core_pairScore 0x456 semanticRows35 B _ _ rowsOK35

theorem tagGroup35 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup35 B = Erdos23Certificate100H8SmallCore.tg35 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x456 (by decide +kernel)
  have auto := checkedAutos 6 0x456 Erdos23Certificate100H8SmallCore.autos35 Erdos23Certificate100H8SmallCore.autOK35
  rw [coreGroup35 B]
  unfold Erdos23Certificate100H8SmallCore.tg35 Erdos23Certificate100H8SmallCore.g35
  exact (core_taggedPairScore_eq B source.tags source.verified 0x456 Erdos23Certificate100H8SmallCore.autos35 auto separate _).symm

def rawGroup36 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup36.group.evaluate B (degreePrunedRootSource B 6 0x45e)

def semanticRows36 : List (ℕ × PairScoredRow 25 6 100 100 0x45e) := [
    (4773641194497801669120000000000000, PairScoredRow.ofLower 0x45e)
  ]

theorem rowsOK36 : semanticRows36.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data36 := by
  simp only [semanticRows36, Erdos23Certificate100H8SmallCore.data36, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup36 (B : AdjMatrix 8) : rawGroup36 B = Erdos23Certificate100H8SmallCore.g36 B := by
  change (EvaluatedRootGroup.prunedPair 0x45e semanticRows36).evaluate B
    (degreePrunedRootSource B 6 0x45e) = _
  exact core_pairScore 0x45e semanticRows36 B _ _ rowsOK36

theorem tagGroup36 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup36 B = Erdos23Certificate100H8SmallCore.tg36 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x45e (by decide +kernel)
  have auto := checkedAutos 6 0x45e Erdos23Certificate100H8SmallCore.autos36 Erdos23Certificate100H8SmallCore.autOK36
  rw [coreGroup36 B]
  unfold Erdos23Certificate100H8SmallCore.tg36 Erdos23Certificate100H8SmallCore.g36
  exact (core_taggedPairScore_eq B source.tags source.verified 0x45e Erdos23Certificate100H8SmallCore.autos36 auto separate _).symm

def rawGroup37 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup37.group.evaluate B (degreePrunedRootSource B 6 0x49e)

def semanticRows37 : List (ℕ × PairScoredRow 25 6 100 100 0x49e) := [
    (3347054516564904410496000, PairScoredRow.ofMoment 0x49e [(0x0, -12151), (0x1, -28126), (0x2, -28126), (0x3, -48403), (0x4, 5865), (0x8, 5865), (0xc, -6504), (0x10, 11253), (0x11, -1468), (0x14, 12174), (0x18, 12174), (0x1c, 30601), (0x20, 11253), (0x22, -1468), (0x24, 12174), (0x28, 12174), (0x2c, 30601), (0x30, 27583), (0x34, 11893), (0x38, 11893), (0x3c, 45270)]),
    (5004638327671466254848000, PairScoredRow.ofMoment 0x49e [(0x0, -19111), (0x1, -25171), (0x2, -25171), (0x3, -34497), (0x4, -14846), (0x8, -14846), (0xc, 3365), (0x10, -3194), (0x11, 1353), (0x14, 11206), (0x18, 11206), (0x1c, 15583), (0x20, -3194), (0x22, 1353), (0x24, 11206), (0x28, 11206), (0x2c, 15583), (0x30, 23960), (0x34, 43801), (0x38, 43801), (0x3c, 36088)])
  ]

theorem rowsOK37 : semanticRows37.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data37 := by
  simp only [semanticRows37, Erdos23Certificate100H8SmallCore.data37, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup37 (B : AdjMatrix 8) : rawGroup37 B = Erdos23Certificate100H8SmallCore.g37 B := by
  change (EvaluatedRootGroup.prunedPair 0x49e semanticRows37).evaluate B
    (degreePrunedRootSource B 6 0x49e) = _
  exact core_pairScore 0x49e semanticRows37 B _ _ rowsOK37

theorem tagGroup37 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup37 B = Erdos23Certificate100H8SmallCore.tg37 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x49e (by decide +kernel)
  have auto := checkedAutos 6 0x49e Erdos23Certificate100H8SmallCore.autos37 Erdos23Certificate100H8SmallCore.autOK37
  rw [coreGroup37 B]
  unfold Erdos23Certificate100H8SmallCore.tg37 Erdos23Certificate100H8SmallCore.g37
  exact (core_taggedPairScore_eq B source.tags source.verified 0x49e Erdos23Certificate100H8SmallCore.autos37 auto separate _).symm

def rawGroup38 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup38.group.evaluate B (degreePrunedRootSource B 6 0x4a0)

def semanticRows38 : List (ℕ × PairScoredRow 25 6 100 100 0x4a0) := [
    (1954394391583331492256000, PairScoredRow.ofMoment 0x4a0 [(0x0, -54140), (0x1, 1970), (0x2, 1970), (0x3, -13488), (0x4, 1970), (0x5, -13488), (0x6, -13488), (0x7, 24654), (0x8, 1970), (0x9, -13488), (0xa, -13488), (0xb, 24654), (0x10, 1970), (0x11, -13488), (0x14, -13488), (0x15, 24654), (0x18, -13488), (0x19, 24654), (0x20, 1970), (0x22, -13488), (0x24, -13488), (0x26, 24654), (0x28, -13488), (0x2a, 24654), (0x30, -13488), (0x34, 24654), (0x38, 24654)]),
    (4805000835175835477568000, PairScoredRow.ofMoment 0x4a0 [(0x7, -35355), (0xb, 35355), (0x15, 35355), (0x19, -35355), (0x26, 35355), (0x2a, -35355), (0x34, -35355), (0x38, 35355)]),
    (13546321793178243521760000, PairScoredRow.ofMoment 0x4a0 [(0x3, 31542), (0x5, -8255), (0x6, -33621), (0x7, 2732), (0x9, 8255), (0xa, 33621), (0xb, -19408), (0x11, -31542), (0x14, 33621), (0x15, 1633), (0x18, -33621), (0x19, 15044), (0x22, -31542), (0x24, 8255), (0x26, 15044), (0x28, -8255), (0x2a, 1633), (0x30, 31542), (0x34, -19408), (0x38, 2732)])
  ]

theorem rowsOK38 : semanticRows38.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data38 := by
  simp only [semanticRows38, Erdos23Certificate100H8SmallCore.data38, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup38 (B : AdjMatrix 8) : rawGroup38 B = Erdos23Certificate100H8SmallCore.g38 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a0 semanticRows38).evaluate B
    (degreePrunedRootSource B 6 0x4a0) = _
  exact core_pairScore 0x4a0 semanticRows38 B _ _ rowsOK38

theorem tagGroup38 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup38 B = Erdos23Certificate100H8SmallCore.tg38 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4a0 (by decide +kernel)
  have auto := checkedAutos 6 0x4a0 Erdos23Certificate100H8SmallCore.autos38 Erdos23Certificate100H8SmallCore.autOK38
  rw [coreGroup38 B]
  unfold Erdos23Certificate100H8SmallCore.tg38 Erdos23Certificate100H8SmallCore.g38
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a0 Erdos23Certificate100H8SmallCore.autos38 auto separate _).symm

def rawGroup39 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup39.group.evaluate B (degreePrunedRootSource B 6 0x4a1)

def semanticRows39 : List (ℕ × PairScoredRow 25 6 100 100 0x4a1) := [
    (34407417085711237548288000, PairScoredRow.ofMoment 0x4a1 [(0x1, 6283), (0x2, -6283), (0x5, 11844), (0x6, -11844), (0x9, 11844), (0xa, -11844), (0x10, -19443), (0x11, -12232), (0x14, -41187), (0x15, -19487), (0x18, -41187), (0x19, -19487), (0x20, 19443), (0x22, 12232), (0x24, 41187), (0x26, 19487), (0x28, 41187), (0x2a, 19487)]),
    (7456211388166764529152000, PairScoredRow.ofMoment 0x4a1 [(0x4, -15108), (0x5, -32478), (0x6, -32478), (0x8, 15108), (0x9, 32478), (0xa, 32478), (0x14, -3479), (0x15, -30585), (0x18, 3479), (0x19, 30585), (0x24, -3479), (0x26, -30585), (0x28, 3479), (0x2a, 30585), (0x34, -27694), (0x38, 27694)]),
    (18790057131087496649472000, PairScoredRow.ofMoment 0x4a1 [(0x4, -7547), (0x5, -4693), (0x6, -4693), (0x8, 7547), (0x9, 4693), (0xa, 4693), (0x14, -2142), (0x15, -47841), (0x18, 2142), (0x19, 47841), (0x24, -2142), (0x26, -47841), (0x28, 2142), (0x2a, 47841), (0x34, 17674), (0x38, -17674)]),
    (16265682531203608419840000000000000, PairScoredRow.ofCut 0x4a1 0x9 0x111045501310050 0x0),
    (40836369655725175357056000, PairScoredRow.ofMoment 0x4a1 [(0x4, -25535), (0x5, -417), (0x6, -417), (0x8, 25535), (0x9, 417), (0xa, 417), (0x14, -28960), (0x15, -36382), (0x18, 28960), (0x19, 36382), (0x24, -28960), (0x26, -36382), (0x28, 28960), (0x2a, 36382), (0x34, 4801), (0x38, -4801)]),
    (7768391015471184096768000, PairScoredRow.ofMoment 0x4a1 [(0x0, -55498), (0x1, 8177), (0x2, 8177), (0x4, -29476), (0x5, -2000), (0x6, -2000), (0x8, -29476), (0x9, -2000), (0xa, -2000), (0x10, 19104), (0x11, -33161), (0x14, -11706), (0x15, 17676), (0x18, -11706), (0x19, 17676), (0x20, 19104), (0x22, -33161), (0x24, -11706), (0x26, 17676), (0x28, -11706), (0x2a, 17676), (0x30, 15924), (0x34, 5093), (0x38, 5093)]),
    (110765055682689269799168000, PairScoredRow.ofMoment 0x4a1 [(0x5, -28750), (0x6, 28750), (0x9, 28750), (0xa, -28750), (0x14, -31708), (0x15, 25847), (0x18, 31708), (0x19, -25847), (0x24, 31708), (0x26, -25847), (0x28, -31708), (0x2a, 25847)]),
    (35927821146073394926080000, PairScoredRow.ofMoment 0x4a1 [(0x1, -44851), (0x2, 44851), (0x5, -1029), (0x6, 1029), (0x9, -1029), (0xa, 1029), (0x10, -26403), (0x11, -13168), (0x14, -20247), (0x15, -25455), (0x18, -20247), (0x19, -25455), (0x20, 26403), (0x22, 13168), (0x24, 20247), (0x26, 25455), (0x28, 20247), (0x2a, 25455)]),
    (52314238920042409774464000, PairScoredRow.ofMoment 0x4a1 [(0x0, -41353), (0x1, -7214), (0x2, -7214), (0x4, -28771), (0x5, -16343), (0x6, -16343), (0x8, -28771), (0x9, -16343), (0xa, -16343), (0x10, 11423), (0x11, 3878), (0x14, -6571), (0x15, 14811), (0x18, -6571), (0x19, 14811), (0x20, 11423), (0x22, 3878), (0x24, -6571), (0x26, 14811), (0x28, -6571), (0x2a, 14811), (0x30, 59320), (0x34, 17346), (0x38, 17346)]),
    (701066351574833561856000, PairScoredRow.ofMoment 0x4a1 [(0x0, -50803), (0x1, -2695), (0x2, -2695), (0x4, -12856), (0x5, 17891), (0x6, 17891), (0x8, -12856), (0x9, 17891), (0xa, 17891), (0x10, 2416), (0x11, -21649), (0x14, -22605), (0x15, 18955), (0x18, -22605), (0x19, 18955), (0x20, 2416), (0x22, -21649), (0x24, -22605), (0x26, 18955), (0x28, -22605), (0x2a, 18955), (0x30, -31844), (0x34, -13217), (0x38, -13217)]),
    (27403228133142870387456000, PairScoredRow.ofMoment 0x4a1 [(0x4, 12395), (0x5, 8039), (0x6, 8039), (0x8, -12395), (0x9, -8039), (0xa, -8039), (0x14, -20365), (0x15, 43742), (0x18, 20365), (0x19, -43742), (0x24, -20365), (0x26, 43742), (0x28, 20365), (0x2a, -43742), (0x34, 7799), (0x38, -7799)])
  ]

theorem rowsOK39 : semanticRows39.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data39 := by
  simp only [semanticRows39, Erdos23Certificate100H8SmallCore.data39, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup39 (B : AdjMatrix 8) : rawGroup39 B = Erdos23Certificate100H8SmallCore.g39 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a1 semanticRows39).evaluate B
    (degreePrunedRootSource B 6 0x4a1) = _
  exact core_pairScore 0x4a1 semanticRows39 B _ _ rowsOK39

theorem tagGroup39 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup39 B = Erdos23Certificate100H8SmallCore.tg39 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4a1 (by decide +kernel)
  have auto := checkedAutos 6 0x4a1 Erdos23Certificate100H8SmallCore.autos39 Erdos23Certificate100H8SmallCore.autOK39
  rw [coreGroup39 B]
  unfold Erdos23Certificate100H8SmallCore.tg39 Erdos23Certificate100H8SmallCore.g39
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a1 Erdos23Certificate100H8SmallCore.autos39 auto separate _).symm

def rawGroup40 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup40.group.evaluate B (degreePrunedRootSource B 6 0x4a3)

def semanticRows40 : List (ℕ × PairScoredRow 25 6 100 100 0x4a3) := [
    (20438446603657680702720000000000000, PairScoredRow.ofUpper 0x4a3),
    (88489810646875983856896000, PairScoredRow.ofMoment 0x4a3 [(0x2, 21967), (0x4, -21967), (0x8, 17100), (0x9, 15646), (0xa, 38993), (0x10, -17100), (0x11, -15646), (0x14, -38993), (0x22, 25728), (0x24, -25728), (0x28, 22778), (0x2a, 35764), (0x30, -22778), (0x34, -35764)]),
    (13919053454465110592256000, PairScoredRow.ofMoment 0x4a3 [(0x2, 24552), (0x4, -24552), (0x8, 26705), (0x9, 26516), (0xa, 33801), (0x10, -26705), (0x11, -26516), (0x14, -33801), (0x22, 3831), (0x24, -3831), (0x28, 9409), (0x2a, 41656), (0x30, -9409), (0x34, -41656)])
  ]

theorem rowsOK40 : semanticRows40.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data40 := by
  simp only [semanticRows40, Erdos23Certificate100H8SmallCore.data40, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup40 (B : AdjMatrix 8) : rawGroup40 B = Erdos23Certificate100H8SmallCore.g40 B := by
  change (EvaluatedRootGroup.prunedPair 0x4a3 semanticRows40).evaluate B
    (degreePrunedRootSource B 6 0x4a3) = _
  exact core_pairScore 0x4a3 semanticRows40 B _ _ rowsOK40

theorem tagGroup40 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup40 B = Erdos23Certificate100H8SmallCore.tg40 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4a3 (by decide +kernel)
  have auto := checkedAutos 6 0x4a3 Erdos23Certificate100H8SmallCore.autos40 Erdos23Certificate100H8SmallCore.autOK40
  rw [coreGroup40 B]
  unfold Erdos23Certificate100H8SmallCore.tg40 Erdos23Certificate100H8SmallCore.g40
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4a3 Erdos23Certificate100H8SmallCore.autos40 auto separate _).symm

def rawGroup41 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup41.group.evaluate B (degreePrunedRootSource B 6 0x4ac)

def semanticRows41 : List (ℕ × PairScoredRow 25 6 100 100 0x4ac) := [
    (62628098376690253693440000000000000, PairScoredRow.ofLower 0x4ac),
    (34090345297043762348160000000000000, PairScoredRow.ofCut 0x4ac 0x3c 0x40002042f 0x0),
    (75803738676557008094208000, PairScoredRow.ofMoment 0x4ac [(0x1, -565), (0x2, 565), (0x4, 15049), (0x5, 43161), (0x8, -15049), (0xa, -43161), (0x10, 12170), (0x11, 29191), (0x14, 10241), (0x15, 21521), (0x18, 25724), (0x20, -12170), (0x22, -29191), (0x24, -25724), (0x28, -10241), (0x2a, -21521), (0x34, 26084), (0x38, -26084)]),
    (43416873288143115780096000, PairScoredRow.ofMoment 0x4ac [(0x1, -33065), (0x2, 33065), (0x4, -19318), (0x5, 11903), (0x8, 19318), (0xa, -11903), (0x10, 5339), (0x11, 23839), (0x14, -4244), (0x15, -27050), (0x18, 14522), (0x20, -5339), (0x22, -23839), (0x24, -14522), (0x28, 4244), (0x2a, 27050), (0x34, 42831), (0x38, -42831)]),
    (13925171353612871987712000, PairScoredRow.ofMoment 0x4ac [(0x1, 2541), (0x2, -2541), (0x4, 35946), (0x5, 25602), (0x8, -35946), (0xa, -25602), (0x10, 30064), (0x11, -8118), (0x14, 27867), (0x15, 32446), (0x18, -1686), (0x20, -30064), (0x22, 8118), (0x24, 1686), (0x28, -27867), (0x2a, -32446), (0x34, 15622), (0x38, -15622)]),
    (37090627561128010560768000, PairScoredRow.ofMoment 0x4ac [(0x0, 25343), (0x1, -3647), (0x2, -3647), (0x3, -51399), (0x4, 35564), (0x5, 10403), (0x8, 35564), (0xa, 10403), (0x10, 22899), (0x11, -2125), (0x14, 29560), (0x15, -15834), (0x18, 3124), (0x20, 22899), (0x22, -2125), (0x24, 3124), (0x28, 29560), (0x2a, -15834), (0x30, -21349), (0x34, 8977), (0x38, 8977)]),
    (8993259746033176373760000, PairScoredRow.ofMoment 0x4ac [(0x0, -33672), (0x1, -29935), (0x2, -29935), (0x3, -35817), (0x4, 8844), (0x5, 18235), (0x8, 8844), (0xa, 18235), (0x10, -22181), (0x11, -15574), (0x14, -5458), (0x15, 27029), (0x18, 1216), (0x20, -22181), (0x22, -15574), (0x24, 1216), (0x28, -5458), (0x2a, 27029), (0x30, 25884), (0x34, 25564), (0x38, 25564)]),
    (31602691707235052253696000, PairScoredRow.ofMoment 0x4ac [(0x1, 4896), (0x2, -4896), (0x4, 1874), (0x5, -29298), (0x8, -1874), (0xa, 29298), (0x10, -5903), (0x11, -11934), (0x14, 71), (0x15, 30591), (0x18, 2799), (0x20, 5903), (0x22, 11934), (0x24, -2799), (0x28, -71), (0x2a, -30591), (0x34, -54710), (0x38, 54710)]),
    (29762314684554643994880000, PairScoredRow.ofMoment 0x4ac [(0x1, 11545), (0x2, -11545), (0x4, -3136), (0x5, 33354), (0x8, 3136), (0xa, -33354), (0x10, -9136), (0x11, 40994), (0x14, 11780), (0x15, 42542), (0x18, 5585), (0x20, 9136), (0x22, -40994), (0x24, -5585), (0x28, -11780), (0x2a, -42542), (0x34, -805), (0x38, 805)])
  ]

theorem rowsOK41 : semanticRows41.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data41 := by
  simp only [semanticRows41, Erdos23Certificate100H8SmallCore.data41, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup41 (B : AdjMatrix 8) : rawGroup41 B = Erdos23Certificate100H8SmallCore.g41 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ac semanticRows41).evaluate B
    (degreePrunedRootSource B 6 0x4ac) = _
  exact core_pairScore 0x4ac semanticRows41 B _ _ rowsOK41

theorem tagGroup41 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup41 B = Erdos23Certificate100H8SmallCore.tg41 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4ac (by decide +kernel)
  have auto := checkedAutos 6 0x4ac Erdos23Certificate100H8SmallCore.autos41 Erdos23Certificate100H8SmallCore.autOK41
  rw [coreGroup41 B]
  unfold Erdos23Certificate100H8SmallCore.tg41 Erdos23Certificate100H8SmallCore.g41
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ac Erdos23Certificate100H8SmallCore.autos41 auto separate _).symm

def rawGroup42 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup42.group.evaluate B (degreePrunedRootSource B 6 0x4ad)

def semanticRows42 : List (ℕ × PairScoredRow 25 6 100 100 0x4ad) := [
    (93453884916300495417600000000000000, PairScoredRow.ofUpper 0x4ad)
  ]

theorem rowsOK42 : semanticRows42.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data42 := by
  simp only [semanticRows42, Erdos23Certificate100H8SmallCore.data42, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup42 (B : AdjMatrix 8) : rawGroup42 B = Erdos23Certificate100H8SmallCore.g42 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ad semanticRows42).evaluate B
    (degreePrunedRootSource B 6 0x4ad) = _
  exact core_pairScore 0x4ad semanticRows42 B _ _ rowsOK42

theorem tagGroup42 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup42 B = Erdos23Certificate100H8SmallCore.tg42 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4ad (by decide +kernel)
  have auto := checkedAutos 6 0x4ad Erdos23Certificate100H8SmallCore.autos42 Erdos23Certificate100H8SmallCore.autOK42
  rw [coreGroup42 B]
  unfold Erdos23Certificate100H8SmallCore.tg42 Erdos23Certificate100H8SmallCore.g42
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ad Erdos23Certificate100H8SmallCore.autos42 auto separate _).symm

def rawGroup43 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup43.group.evaluate B (degreePrunedRootSource B 6 0x4ec)

def semanticRows43 : List (ℕ × PairScoredRow 25 6 100 100 0x4ec) := [
    (193233746822291062272000, PairScoredRow.ofMoment 0x4ec [(0x0, 42355), (0x1, 32067), (0x2, 14436), (0x3, 2622), (0x4, 14436), (0x5, 2622), (0x8, 30472), (0xa, 5327), (0x10, 30472), (0x14, 5327), (0x18, 11352), (0x20, 12740), (0x22, -22520), (0x24, -22520), (0x28, -9666), (0x2a, -40358), (0x30, -9666), (0x34, -40358), (0x38, -9139)])
  ]

theorem rowsOK43 : semanticRows43.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data43 := by
  simp only [semanticRows43, Erdos23Certificate100H8SmallCore.data43, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup43 (B : AdjMatrix 8) : rawGroup43 B = Erdos23Certificate100H8SmallCore.g43 B := by
  change (EvaluatedRootGroup.prunedPair 0x4ec semanticRows43).evaluate B
    (degreePrunedRootSource B 6 0x4ec) = _
  exact core_pairScore 0x4ec semanticRows43 B _ _ rowsOK43

theorem tagGroup43 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup43 B = Erdos23Certificate100H8SmallCore.tg43 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x4ec (by decide +kernel)
  have auto := checkedAutos 6 0x4ec Erdos23Certificate100H8SmallCore.autos43 Erdos23Certificate100H8SmallCore.autOK43
  rw [coreGroup43 B]
  unfold Erdos23Certificate100H8SmallCore.tg43 Erdos23Certificate100H8SmallCore.g43
  exact (core_taggedPairScore_eq B source.tags source.verified 0x4ec Erdos23Certificate100H8SmallCore.autos43 auto separate _).symm

def rawGroup44 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup44.group.evaluate B (degreePrunedRootSource B 6 0xcde)

def semanticRows44 : List (ℕ × PairScoredRow 25 6 100 100 0xcde) := [
    (785893163589256970016000, PairScoredRow.ofMoment 0xcde [(0x0, -21461), (0x1, -11996), (0x2, -11996), (0x3, 741), (0x4, -25535), (0x8, -25535), (0xc, 11634), (0x10, -25535), (0x14, 11634), (0x18, 11634), (0x1c, 38061), (0x20, -25535), (0x24, 11634), (0x28, 11634), (0x2c, 38061), (0x30, 11634), (0x34, 38061), (0x38, 38061), (0x3c, 6014)])
  ]

theorem rowsOK44 : semanticRows44.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data44 := by
  simp only [semanticRows44, Erdos23Certificate100H8SmallCore.data44, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup44 (B : AdjMatrix 8) : rawGroup44 B = Erdos23Certificate100H8SmallCore.g44 B := by
  change (EvaluatedRootGroup.prunedPair 0xcde semanticRows44).evaluate B
    (degreePrunedRootSource B 6 0xcde) = _
  exact core_pairScore 0xcde semanticRows44 B _ _ rowsOK44

theorem tagGroup44 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup44 B = Erdos23Certificate100H8SmallCore.tg44 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xcde (by decide +kernel)
  have auto := checkedAutos 6 0xcde Erdos23Certificate100H8SmallCore.autos44 Erdos23Certificate100H8SmallCore.autOK44
  rw [coreGroup44 B]
  unfold Erdos23Certificate100H8SmallCore.tg44 Erdos23Certificate100H8SmallCore.g44
  exact (core_taggedPairScore_eq B source.tags source.verified 0xcde Erdos23Certificate100H8SmallCore.autos44 auto separate _).symm

def rawGroup45 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup45.group.evaluate B (degreePrunedRootSource B 6 0xce0)

def semanticRows45 : List (ℕ × PairScoredRow 25 6 100 100 0xce0) := [
    (26154037033751352093984000, PairScoredRow.ofMoment 0xce0 [(0x5, -713), (0x6, -713), (0x7, -49990), (0x9, 713), (0xa, 713), (0xb, 49990), (0x14, 713), (0x18, -713), (0x24, 713), (0x28, -713), (0x34, 49990), (0x38, -49990)]),
    (4049857602060311454336000, PairScoredRow.ofMoment 0xce0 [(0x0, -52202), (0x1, -24581), (0x2, -24581), (0x3, 39234), (0x4, -5201), (0x5, -3443), (0x6, -3443), (0x7, 20190), (0x8, -5201), (0x9, -3443), (0xa, -3443), (0xb, 20190), (0x10, -24581), (0x14, -3443), (0x18, -3443), (0x20, -24581), (0x24, -3443), (0x28, -3443), (0x30, 39234), (0x34, 20190), (0x38, 20190)]),
    (4651288926389292138336000, PairScoredRow.ofMoment 0xce0 [(0x0, 44474), (0x1, 16601), (0x2, 16601), (0x3, -9050), (0x4, 44086), (0x5, 5312), (0x6, 5312), (0x7, -25705), (0x8, 44086), (0x9, 5312), (0xa, 5312), (0xb, -25705), (0x10, 16601), (0x14, 5312), (0x18, 5312), (0x20, 16601), (0x24, 5312), (0x28, 5312), (0x30, -9050), (0x34, -25705), (0x38, -25705)]),
    (10012349223324766378368000, PairScoredRow.ofMoment 0xce0 [(0x0, 49123), (0x1, 37697), (0x2, 37697), (0x3, -8446), (0x4, -5219), (0x5, -3378), (0x6, -3378), (0x7, -20088), (0x8, -5219), (0x9, -3378), (0xa, -3378), (0xb, -20088), (0x10, 37697), (0x14, -3378), (0x18, -3378), (0x20, 37697), (0x24, -3378), (0x28, -3378), (0x30, -8446), (0x34, -20088), (0x38, -20088)])
  ]

theorem rowsOK45 : semanticRows45.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data45 := by
  simp only [semanticRows45, Erdos23Certificate100H8SmallCore.data45, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup45 (B : AdjMatrix 8) : rawGroup45 B = Erdos23Certificate100H8SmallCore.g45 B := by
  change (EvaluatedRootGroup.prunedPair 0xce0 semanticRows45).evaluate B
    (degreePrunedRootSource B 6 0xce0) = _
  exact core_pairScore 0xce0 semanticRows45 B _ _ rowsOK45

theorem tagGroup45 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup45 B = Erdos23Certificate100H8SmallCore.tg45 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xce0 (by decide +kernel)
  have auto := checkedAutos 6 0xce0 Erdos23Certificate100H8SmallCore.autos45 Erdos23Certificate100H8SmallCore.autOK45
  rw [coreGroup45 B]
  unfold Erdos23Certificate100H8SmallCore.tg45 Erdos23Certificate100H8SmallCore.g45
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce0 Erdos23Certificate100H8SmallCore.autos45 auto separate _).symm

def rawGroup46 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup46.group.evaluate B (degreePrunedRootSource B 6 0xce2)

def semanticRows46 : List (ℕ × PairScoredRow 25 6 100 100 0xce2) := [
    (9448619478855897795840000, PairScoredRow.ofMoment 0xce2 [(0x0, 17036), (0x1, 8069), (0x2, -19563), (0x3, -9900), (0x4, 31718), (0x6, 3845), (0x8, -19134), (0x9, -18594), (0xa, -28530), (0xb, -47248), (0x10, 11756), (0x14, 37542), (0x18, -20333), (0x20, 11756), (0x24, 37542), (0x28, -20333), (0x30, 12604), (0x34, 17088), (0x38, -3444)])
  ]

theorem rowsOK46 : semanticRows46.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data46 := by
  simp only [semanticRows46, Erdos23Certificate100H8SmallCore.data46, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup46 (B : AdjMatrix 8) : rawGroup46 B = Erdos23Certificate100H8SmallCore.g46 B := by
  change (EvaluatedRootGroup.prunedPair 0xce2 semanticRows46).evaluate B
    (degreePrunedRootSource B 6 0xce2) = _
  exact core_pairScore 0xce2 semanticRows46 B _ _ rowsOK46

theorem tagGroup46 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup46 B = Erdos23Certificate100H8SmallCore.tg46 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xce2 (by decide +kernel)
  have auto := checkedAutos 6 0xce2 Erdos23Certificate100H8SmallCore.autos46 Erdos23Certificate100H8SmallCore.autOK46
  rw [coreGroup46 B]
  unfold Erdos23Certificate100H8SmallCore.tg46 Erdos23Certificate100H8SmallCore.g46
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce2 Erdos23Certificate100H8SmallCore.autos46 auto separate _).symm

def rawGroup47 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup47.group.evaluate B (degreePrunedRootSource B 6 0xce6)

def semanticRows47 : List (ℕ × PairScoredRow 25 6 100 100 0xce6) := [
    (18749578158916158597120000000000000, PairScoredRow.ofLower 0xce6),
    (34422275287687770983808000, PairScoredRow.ofMoment 0xce6 [(0x1, 49895), (0x2, -49895), (0x9, 50105), (0xa, -50105)])
  ]

theorem rowsOK47 : semanticRows47.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data47 := by
  simp only [semanticRows47, Erdos23Certificate100H8SmallCore.data47, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup47 (B : AdjMatrix 8) : rawGroup47 B = Erdos23Certificate100H8SmallCore.g47 B := by
  change (EvaluatedRootGroup.prunedPair 0xce6 semanticRows47).evaluate B
    (degreePrunedRootSource B 6 0xce6) = _
  exact core_pairScore 0xce6 semanticRows47 B _ _ rowsOK47

theorem tagGroup47 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup47 B = Erdos23Certificate100H8SmallCore.tg47 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xce6 (by decide +kernel)
  have auto := checkedAutos 6 0xce6 Erdos23Certificate100H8SmallCore.autos47 Erdos23Certificate100H8SmallCore.autOK47
  rw [coreGroup47 B]
  unfold Erdos23Certificate100H8SmallCore.tg47 Erdos23Certificate100H8SmallCore.g47
  exact (core_taggedPairScore_eq B source.tags source.verified 0xce6 Erdos23Certificate100H8SmallCore.autos47 auto separate _).symm

def rawGroup48 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup48.group.evaluate B (degreePrunedRootSource B 6 0xcec)

def semanticRows48 : List (ℕ × PairScoredRow 25 6 100 100 0xcec) := [
    (7794140471602054416000000000000000, PairScoredRow.ofLower 0xcec),
    (7083849097928816535168000, PairScoredRow.ofMoment 0xcec [(0x0, 2309), (0x1, -25277), (0x2, -25277), (0x3, -53053), (0x4, 9964), (0x5, -17579), (0x8, 9964), (0xa, -17579), (0x10, 18270), (0x14, 20107), (0x18, 20107), (0x20, 18270), (0x24, 20107), (0x28, 20107), (0x30, 21789), (0x34, 34102), (0x38, 34102)])
  ]

theorem rowsOK48 : semanticRows48.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data48 := by
  simp only [semanticRows48, Erdos23Certificate100H8SmallCore.data48, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup48 (B : AdjMatrix 8) : rawGroup48 B = Erdos23Certificate100H8SmallCore.g48 B := by
  change (EvaluatedRootGroup.prunedPair 0xcec semanticRows48).evaluate B
    (degreePrunedRootSource B 6 0xcec) = _
  exact core_pairScore 0xcec semanticRows48 B _ _ rowsOK48

theorem tagGroup48 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup48 B = Erdos23Certificate100H8SmallCore.tg48 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xcec (by decide +kernel)
  have auto := checkedAutos 6 0xcec Erdos23Certificate100H8SmallCore.autos48 Erdos23Certificate100H8SmallCore.autOK48
  rw [coreGroup48 B]
  unfold Erdos23Certificate100H8SmallCore.tg48 Erdos23Certificate100H8SmallCore.g48
  exact (core_taggedPairScore_eq B source.tags source.verified 0xcec Erdos23Certificate100H8SmallCore.autos48 auto separate _).symm

def rawGroup49 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup49.group.evaluate B (degreePrunedRootSource B 6 0xd70)

def semanticRows49 : List (ℕ × PairScoredRow 25 6 100 100 0xd70) := [
    (12522477581440408036224000, PairScoredRow.ofMoment 0xd70 [(0x1, 1183), (0x2, 22206), (0x3, 30889), (0x4, -23389), (0x5, -29327), (0x6, -1562), (0x8, 1183), (0x9, 2399), (0x10, 22206), (0x12, 45034), (0x18, 30889), (0x20, -23389), (0x24, -47432), (0x28, -29327), (0x30, -1562)]),
    (6065699861682893101824000, PairScoredRow.ofMoment 0xd70 [(0x0, 67936), (0x1, 21975), (0x2, 21975), (0x3, 2433), (0x4, 21975), (0x5, 2433), (0x6, 2433), (0x7, -34612), (0x8, 21975), (0x9, -4310), (0x10, 21975), (0x12, -4310), (0x18, 2433), (0x20, 21975), (0x24, -4310), (0x28, 2433), (0x30, 2433), (0x38, -34612)]),
    (44401459308363971928576000, PairScoredRow.ofMoment 0xd70 [(0x1, -20302), (0x2, -20302), (0x3, -25719), (0x4, -20302), (0x5, -25719), (0x6, -25719), (0x7, -42179), (0x8, 20302), (0x10, 20302), (0x18, 25719), (0x20, 20302), (0x28, 25719), (0x30, 25719), (0x38, 42179)])
  ]

theorem rowsOK49 : semanticRows49.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data49 := by
  simp only [semanticRows49, Erdos23Certificate100H8SmallCore.data49, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup49 (B : AdjMatrix 8) : rawGroup49 B = Erdos23Certificate100H8SmallCore.g49 B := by
  change (EvaluatedRootGroup.prunedPair 0xd70 semanticRows49).evaluate B
    (degreePrunedRootSource B 6 0xd70) = _
  exact core_pairScore 0xd70 semanticRows49 B _ _ rowsOK49

theorem tagGroup49 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup49 B = Erdos23Certificate100H8SmallCore.tg49 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xd70 (by decide +kernel)
  have auto := checkedAutos 6 0xd70 Erdos23Certificate100H8SmallCore.autos49 Erdos23Certificate100H8SmallCore.autOK49
  rw [coreGroup49 B]
  unfold Erdos23Certificate100H8SmallCore.tg49 Erdos23Certificate100H8SmallCore.g49
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd70 Erdos23Certificate100H8SmallCore.autos49 auto separate _).symm

def rawGroup50 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup50.group.evaluate B (degreePrunedRootSource B 6 0xd78)

def semanticRows50 : List (ℕ × PairScoredRow 25 6 100 100 0xd78) := [
    (11279878853905938253824000, PairScoredRow.ofMoment 0xd78 [(0x1, -13381), (0x2, -11597), (0x3, -31369), (0x4, -11597), (0x5, -31369), (0x6, -32043), (0x7, -39462), (0x8, 13381), (0x10, 11597), (0x18, 31369), (0x20, 11597), (0x28, 31369), (0x30, 32043), (0x38, 39462)])
  ]

theorem rowsOK50 : semanticRows50.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data50 := by
  simp only [semanticRows50, Erdos23Certificate100H8SmallCore.data50, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup50 (B : AdjMatrix 8) : rawGroup50 B = Erdos23Certificate100H8SmallCore.g50 B := by
  change (EvaluatedRootGroup.prunedPair 0xd78 semanticRows50).evaluate B
    (degreePrunedRootSource B 6 0xd78) = _
  exact core_pairScore 0xd78 semanticRows50 B _ _ rowsOK50

theorem tagGroup50 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup50 B = Erdos23Certificate100H8SmallCore.tg50 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xd78 (by decide +kernel)
  have auto := checkedAutos 6 0xd78 Erdos23Certificate100H8SmallCore.autos50 Erdos23Certificate100H8SmallCore.autOK50
  rw [coreGroup50 B]
  unfold Erdos23Certificate100H8SmallCore.tg50 Erdos23Certificate100H8SmallCore.g50
  exact (core_taggedPairScore_eq B source.tags source.verified 0xd78 Erdos23Certificate100H8SmallCore.autos50 auto separate _).symm

def rawGroup51 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup51.group.evaluate B (degreePrunedRootSource B 6 0xdf8)

def semanticRows51 : List (ℕ × PairScoredRow 25 6 100 100 0xdf8) := [
    (20251782849987680080320000000000000, PairScoredRow.ofLower 0xdf8),
    (5605854828068305863360000, PairScoredRow.ofMoment 0xdf8 [(0x1, -29382), (0x2, -29382), (0x3, -39290), (0x4, 26400), (0x5, 12699), (0x6, 12699), (0x7, -26648), (0x8, 29382), (0x10, 29382), (0x18, 39290), (0x20, -26400), (0x28, -12699), (0x30, -12699), (0x38, 26648)])
  ]

theorem rowsOK51 : semanticRows51.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data51 := by
  simp only [semanticRows51, Erdos23Certificate100H8SmallCore.data51, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup51 (B : AdjMatrix 8) : rawGroup51 B = Erdos23Certificate100H8SmallCore.g51 B := by
  change (EvaluatedRootGroup.prunedPair 0xdf8 semanticRows51).evaluate B
    (degreePrunedRootSource B 6 0xdf8) = _
  exact core_pairScore 0xdf8 semanticRows51 B _ _ rowsOK51

theorem tagGroup51 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup51 B = Erdos23Certificate100H8SmallCore.tg51 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0xdf8 (by decide +kernel)
  have auto := checkedAutos 6 0xdf8 Erdos23Certificate100H8SmallCore.autos51 Erdos23Certificate100H8SmallCore.autOK51
  rw [coreGroup51 B]
  unfold Erdos23Certificate100H8SmallCore.tg51 Erdos23Certificate100H8SmallCore.g51
  exact (core_taggedPairScore_eq B source.tags source.verified 0xdf8 Erdos23Certificate100H8SmallCore.autos51 auto separate _).symm

def rawGroup52 (B : AdjMatrix 8) : ℤ := Erdos23Certificate100H8SmallGroup52.group.evaluate B (degreePrunedRootSource B 6 0x1df8)

def semanticRows52 : List (ℕ × PairScoredRow 25 6 100 100 0x1df8) := [
    (765285620174409882240000, PairScoredRow.ofMoment 0x1df8 [(0x1, 25946), (0x2, 25946), (0x3, -15607), (0x4, 25946), (0x5, -15607), (0x6, -15607), (0x7, 47432), (0x8, -25946), (0x10, -25946), (0x18, 15607), (0x20, -25946), (0x28, 15607), (0x30, 15607), (0x38, -47432)])
  ]

theorem rowsOK52 : semanticRows52.map (fun (w,r) => (w, fun key => r.evaluate (proofKey key))) = Erdos23Certificate100H8SmallCore.data52 := by
  simp only [semanticRows52, Erdos23Certificate100H8SmallCore.data52, List.map_cons, List.map_nil,
    core_cutPair, core_momentPair, core_upperPair, core_lowerPair] <;> rfl

theorem coreGroup52 (B : AdjMatrix 8) : rawGroup52 B = Erdos23Certificate100H8SmallCore.g52 B := by
  change (EvaluatedRootGroup.prunedPair 0x1df8 semanticRows52).evaluate B
    (degreePrunedRootSource B 6 0x1df8) = _
  exact core_pairScore 0x1df8 semanticRows52 B _ _ rowsOK52

theorem tagGroup52 (B : AdjMatrix 8)
    (source : RootTagSource B 6 Erdos23Certificate100H8SmallTags.models6) : rawGroup52 B = Erdos23Certificate100H8SmallCore.tg52 B source.tags := by
  have separate := tag_model_separated Erdos23Certificate100H8SmallTags.models6 Erdos23Certificate100H8SmallTags.modelSeparation6
    source.tags source.recognized 0x1df8 (by decide +kernel)
  have auto := checkedAutos 6 0x1df8 Erdos23Certificate100H8SmallCore.autos52 Erdos23Certificate100H8SmallCore.autOK52
  rw [coreGroup52 B]
  unfold Erdos23Certificate100H8SmallCore.tg52 Erdos23Certificate100H8SmallCore.g52
  exact (core_taggedPairScore_eq B source.tags source.verified 0x1df8 Erdos23Certificate100H8SmallCore.autos52 auto separate _).symm

theorem score_eq_groups (B : AdjMatrix 8) :
    score B = rawGroup0 B + (rawGroup1 B + (rawGroup2 B + (rawGroup3 B + (rawGroup4 B + (rawGroup5 B + (rawGroup6 B + (rawGroup7 B + (rawGroup8 B + (rawGroup9 B + (rawGroup10 B + (rawGroup11 B + (rawGroup12 B + (rawGroup13 B + (rawGroup14 B + (rawGroup15 B + (rawGroup16 B + (rawGroup17 B + (rawGroup18 B + (rawGroup19 B + (rawGroup20 B + (rawGroup21 B + (rawGroup22 B + (rawGroup23 B + (rawGroup24 B + (rawGroup25 B + (rawGroup26 B + (rawGroup27 B + (rawGroup28 B + (rawGroup29 B + (rawGroup30 B + (rawGroup31 B + (rawGroup32 B + (rawGroup33 B + (rawGroup34 B + (rawGroup35 B + (rawGroup36 B + (rawGroup37 B + (rawGroup38 B + (rawGroup39 B + (rawGroup40 B + (rawGroup41 B + (rawGroup42 B + (rawGroup43 B + (rawGroup44 B + (rawGroup45 B + (rawGroup46 B + (rawGroup47 B + (rawGroup48 B + (rawGroup49 B + (rawGroup50 B + (rawGroup51 B + (rawGroup52 B + 0)))))))))))))))))))))))))))))))))))))))))))))))))))) := rfl

end Erdos23Certificate100H8Small
