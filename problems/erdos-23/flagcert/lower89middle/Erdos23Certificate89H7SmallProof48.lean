import Erdos23Certificate89H7SmallData48
import Erdos23Certificate89H8Matrix48Checked
import Erdos23Certificate89H8CoreTagged
import FlagReplayCoreTaggedProof
import FlagReplayTaggedOrbit
import FlagReplayGramHalfProof
import FlagHosts8DeletionData
import FlagHosts7
import DeletionWordReplay

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration Erdos23RegularEight
open Erdos23Certificate89H8Core

def lowerGroup48 : EvaluatedRootGroup 25 7 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 3) (d := 128) 0x0 (by decide) codeBound_two_three Erdos23Certificate89H8Group48.rows
    (vectorIndexedCoefficient Erdos23Certificate89H8Group48.codes Erdos23Certificate89H8Group48.vectors Erdos23Certificate89H8Group48.ranks)
    (vectorIndexedCoefficient_eq Erdos23Certificate89H8Group48.codes Erdos23Certificate89H8Group48.rows Erdos23Certificate89H8Group48.vectors
      Erdos23Certificate89H8Group48.vectorsCorrect Erdos23Certificate89H8Group48.covers Erdos23Certificate89H8Group48.ranks Erdos23Certificate89H8Group48.ranksCorrect)

def lowerRows48 : List (Nat × GraphRow 25 7 89 89) :=
  lowerGroup48.group.plainRows.map fun (w,r) => (w,r.graphRow)

theorem score_eq48 (B : AdjMatrix 7) (symm : Symmetric B) (ts : List (RootTag 7))
    (ok : checkFootprintTags B 3 ts = true) (valid : checkTagLabels models3 ts = true) :
    score48 B ts = certifiedScore lowerRows48 B := by
  have auto : autos48 = compactRootLists (Erdos23Enumeration.matrix 3 0x0) 3 (Erdos23Enumeration.matrix 3 0x0) := by decide +kernel
  have separate := tag_model_separated models3 modelOK3 ts valid 0x0 (by decide +kernel)
  have indexed : indexed48 = denseCoefficient 128 50 vectors48 ranks48 :=
    funext fun a => funext (indexed_eq48 a)
  have sy : ∀ a b, orbitCoefficient autos48 indexed48 a b = orbitCoefficient autos48 indexed48 b a := by
    apply core_orbitCoeff_symm
    rw [indexed]
    exact core_denseCoeff_symm _ _ _ _
  unfold score48
  rw [core_halfOrbitGramRoots _ _ _ _ _ sy, indexed]
  trans fastOrbitBlock 25 B (Erdos23Enumeration.matrix 3 0x0)
    (listAveragedTwo (Erdos23Enumeration.matrix 3 0x0) (Erd23Core.denseCoefficient 128 50 vectors48 ranks48))
  · apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x0 symm ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (Erdos23Enumeration.matrix 3 0x0) autos48 auto, listAveragedTwo_eq]
  rw [← core_orbitGram 25 B (Erdos23Enumeration.matrix 3 0x0) autos48 auto
    (Erd23Core.denseCoefficient 128 50 vectors48 ranks48)]
  have reflected : (lowerGroup48.evaluate B (degreePrunedRootSource B 3 0x0)) =
      orbitGram 25 B (Erd23Core.matrix 3 0x0) autos48 (denseCoefficient 128 50 vectors48 ranks48) := by
    unfold lowerGroup48
    exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm autos48 auto
  rw [core_matrix] at reflected
  rw [← reflected]
  calc
    _ = cachedGroupedScoreExec B [⟨lowerGroup48.group, degreePrunedRootSource B 3 0x0⟩] := lowerGroup48.correct _ _
    _ = _ := by rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl

theorem promote48 (word : Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word FlagHosts7.masks7 witnesses = true)
    (verified : ∀ i : Fin FlagHosts7.masks7.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 FlagHosts7.masks7[i.val])) :
    Erdos23Certificate89H8Group48.group.evaluate (Erdos23Enumeration.matrix 8 word)
      (degreePrunedRootSource (Erdos23Enumeration.matrix 8 word) 3 0x0) =
        deletionLookupScore 7 scores witnesses := by
  let B := Erdos23Enumeration.matrix 8 word
  calc
    _ = cachedGroupedScoreExec B [⟨Erdos23Certificate89H8Group48.group.group, degreePrunedRootSource B 3 0x0⟩] := Erdos23Certificate89H8Group48.group.correct _ _
    _ = certifiedScore (lowerRows48.map fun (w,r) => (w,r.addHostVertex)) B := by
      rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl
    _ = _ := by
      rw [certifiedScore_addHostVertex]
      exact (deletionLookupScore_eq word FlagHosts7.masks7 scores witnesses (certifiedScore lowerRows48)
        (averageNumerator_relabel _) checked verified).symm

end Erdos23Certificate89H7Small
