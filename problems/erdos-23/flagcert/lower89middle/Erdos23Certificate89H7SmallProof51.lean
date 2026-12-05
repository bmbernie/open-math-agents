import Erdos23Certificate89H7SmallData51
import Erdos23Certificate89H8Matrix51Checked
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

def lowerGroup51 : EvaluatedRootGroup 25 7 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 2) (d := 32) 0x1 (by decide) smallFlagCode_two_lt Erdos23Certificate89H8Group51.rows
    (vectorIndexedCoefficient Erdos23Certificate89H8Group51.codes Erdos23Certificate89H8Group51.vectors Erdos23Certificate89H8Group51.ranks)
    (vectorIndexedCoefficient_eq Erdos23Certificate89H8Group51.codes Erdos23Certificate89H8Group51.rows Erdos23Certificate89H8Group51.vectors
      Erdos23Certificate89H8Group51.vectorsCorrect Erdos23Certificate89H8Group51.covers Erdos23Certificate89H8Group51.ranks Erdos23Certificate89H8Group51.ranksCorrect)

def lowerRows51 : List (Nat × GraphRow 25 7 89 89) :=
  lowerGroup51.group.plainRows.map fun (w,r) => (w,r.graphRow)

theorem score_eq51 (B : AdjMatrix 7) (symm : Symmetric B) (ts : List (RootTag 7))
    (ok : checkFootprintTags B 2 ts = true) (valid : checkTagLabels models2 ts = true) :
    score51 B ts = certifiedScore lowerRows51 B := by
  have auto : autos51 = compactRootLists (Erdos23Enumeration.matrix 2 0x1) 2 (Erdos23Enumeration.matrix 2 0x1) := by decide +kernel
  have separate := tag_model_separated models2 modelOK2 ts valid 0x1 (by decide +kernel)
  have indexed : indexed51 = denseCoefficient 32 6 vectors51 ranks51 :=
    funext fun a => funext (indexed_eq51 a)
  have sy : ∀ a b, orbitCoefficient autos51 indexed51 a b = orbitCoefficient autos51 indexed51 b a := by
    apply core_orbitCoeff_symm
    rw [indexed]
    exact core_denseCoeff_symm _ _ _ _
  unfold score51
  rw [core_halfOrbitGramRoots _ _ _ _ _ sy, indexed]
  trans fastOrbitBlock 25 B (Erdos23Enumeration.matrix 2 0x1)
    (listAveragedTwo (Erdos23Enumeration.matrix 2 0x1) (Erd23Core.denseCoefficient 32 6 vectors51 ranks51))
  · apply orbitGramRoots_tagged_eq (k := 2) 25 B 0x1 symm ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (Erdos23Enumeration.matrix 2 0x1) autos51 auto, listAveragedTwo_eq]
  rw [← core_orbitGram 25 B (Erdos23Enumeration.matrix 2 0x1) autos51 auto
    (Erd23Core.denseCoefficient 32 6 vectors51 ranks51)]
  have reflected : (lowerGroup51.evaluate B (degreePrunedRootSource B 2 0x1)) =
      orbitGram 25 B (Erd23Core.matrix 2 0x1) autos51 (denseCoefficient 32 6 vectors51 ranks51) := by
    unfold lowerGroup51
    exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm autos51 auto
  rw [core_matrix] at reflected
  rw [← reflected]
  calc
    _ = cachedGroupedScoreExec B [⟨lowerGroup51.group, degreePrunedRootSource B 2 0x1⟩] := lowerGroup51.correct _ _
    _ = _ := by rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl

theorem promote51 (word : Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word FlagHosts7.masks7 witnesses = true)
    (verified : ∀ i : Fin FlagHosts7.masks7.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 FlagHosts7.masks7[i.val])) :
    Erdos23Certificate89H8Group51.group.evaluate (Erdos23Enumeration.matrix 8 word)
      (degreePrunedRootSource (Erdos23Enumeration.matrix 8 word) 2 0x1) =
        deletionLookupScore 7 scores witnesses := by
  let B := Erdos23Enumeration.matrix 8 word
  calc
    _ = cachedGroupedScoreExec B [⟨Erdos23Certificate89H8Group51.group.group, degreePrunedRootSource B 2 0x1⟩] := Erdos23Certificate89H8Group51.group.correct _ _
    _ = certifiedScore (lowerRows51.map fun (w,r) => (w,r.addHostVertex)) B := by
      rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl
    _ = _ := by
      rw [certifiedScore_addHostVertex]
      exact (deletionLookupScore_eq word FlagHosts7.masks7 scores witnesses (certifiedScore lowerRows51)
        (averageNumerator_relabel _) checked verified).symm

end Erdos23Certificate89H7Small
