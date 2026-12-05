import Erdos23Certificate89H7SmallData49
import Erdos23Certificate89H8Matrix49Checked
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

def lowerGroup49 : EvaluatedRootGroup 25 7 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 2) (d := 32) 0x0 (by decide) smallFlagCode_two_lt Erdos23Certificate89H8Group49.rows
    (vectorIndexedCoefficient Erdos23Certificate89H8Group49.codes Erdos23Certificate89H8Group49.vectors Erdos23Certificate89H8Group49.ranks)
    (vectorIndexedCoefficient_eq Erdos23Certificate89H8Group49.codes Erdos23Certificate89H8Group49.rows Erdos23Certificate89H8Group49.vectors
      Erdos23Certificate89H8Group49.vectorsCorrect Erdos23Certificate89H8Group49.covers Erdos23Certificate89H8Group49.ranks Erdos23Certificate89H8Group49.ranksCorrect)

def lowerRows49 : List (Nat × GraphRow 25 7 89 89) :=
  lowerGroup49.group.plainRows.map fun (w,r) => (w,r.graphRow)

theorem score_eq49 (B : AdjMatrix 7) (symm : Symmetric B) (ts : List (RootTag 7))
    (ok : checkFootprintTags B 2 ts = true) (valid : checkTagLabels models2 ts = true) :
    score49 B ts = certifiedScore lowerRows49 B := by
  have auto : autos49 = compactRootLists (Erdos23Enumeration.matrix 2 0x0) 2 (Erdos23Enumeration.matrix 2 0x0) := by decide +kernel
  have separate := tag_model_separated models2 modelOK2 ts valid 0x0 (by decide +kernel)
  have indexed : indexed49 = denseCoefficient 32 8 vectors49 ranks49 :=
    funext fun a => funext (indexed_eq49 a)
  have sy : ∀ a b, orbitCoefficient autos49 indexed49 a b = orbitCoefficient autos49 indexed49 b a := by
    apply core_orbitCoeff_symm
    rw [indexed]
    exact core_denseCoeff_symm _ _ _ _
  unfold score49
  rw [core_halfOrbitGramRoots _ _ _ _ _ sy, indexed]
  trans fastOrbitBlock 25 B (Erdos23Enumeration.matrix 2 0x0)
    (listAveragedTwo (Erdos23Enumeration.matrix 2 0x0) (Erd23Core.denseCoefficient 32 8 vectors49 ranks49))
  · apply orbitGramRoots_tagged_eq (k := 2) 25 B 0x0 symm ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (Erdos23Enumeration.matrix 2 0x0) autos49 auto, listAveragedTwo_eq]
  rw [← core_orbitGram 25 B (Erdos23Enumeration.matrix 2 0x0) autos49 auto
    (Erd23Core.denseCoefficient 32 8 vectors49 ranks49)]
  have reflected : (lowerGroup49.evaluate B (degreePrunedRootSource B 2 0x0)) =
      orbitGram 25 B (Erd23Core.matrix 2 0x0) autos49 (denseCoefficient 32 8 vectors49 ranks49) := by
    unfold lowerGroup49
    exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm autos49 auto
  rw [core_matrix] at reflected
  rw [← reflected]
  calc
    _ = cachedGroupedScoreExec B [⟨lowerGroup49.group, degreePrunedRootSource B 2 0x0⟩] := lowerGroup49.correct _ _
    _ = _ := by rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl

theorem promote49 (word : Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word FlagHosts7.masks7 witnesses = true)
    (verified : ∀ i : Fin FlagHosts7.masks7.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 FlagHosts7.masks7[i.val])) :
    Erdos23Certificate89H8Group49.group.evaluate (Erdos23Enumeration.matrix 8 word)
      (degreePrunedRootSource (Erdos23Enumeration.matrix 8 word) 2 0x0) =
        deletionLookupScore 7 scores witnesses := by
  let B := Erdos23Enumeration.matrix 8 word
  calc
    _ = cachedGroupedScoreExec B [⟨Erdos23Certificate89H8Group49.group.group, degreePrunedRootSource B 2 0x0⟩] := Erdos23Certificate89H8Group49.group.correct _ _
    _ = certifiedScore (lowerRows49.map fun (w,r) => (w,r.addHostVertex)) B := by
      rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl
    _ = _ := by
      rw [certifiedScore_addHostVertex]
      exact (deletionLookupScore_eq word FlagHosts7.masks7 scores witnesses (certifiedScore lowerRows49)
        (averageNumerator_relabel _) checked verified).symm

end Erdos23Certificate89H7Small
