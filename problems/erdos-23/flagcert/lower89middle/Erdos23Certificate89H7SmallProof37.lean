import Erdos23Certificate89H7SmallData37
import Erdos23Certificate89H8Matrix37Checked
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

def lowerGroup37 : EvaluatedRootGroup 25 7 89 89 :=
  EvaluatedRootGroup.fastOrbitMomentTwo (k := 3) (d := 128) 0x1 (by decide) codeBound_two_three Erdos23Certificate89H8Group37.rows
    (vectorIndexedCoefficient Erdos23Certificate89H8Group37.codes Erdos23Certificate89H8Group37.vectors Erdos23Certificate89H8Group37.ranks)
    (vectorIndexedCoefficient_eq Erdos23Certificate89H8Group37.codes Erdos23Certificate89H8Group37.rows Erdos23Certificate89H8Group37.vectors
      Erdos23Certificate89H8Group37.vectorsCorrect Erdos23Certificate89H8Group37.covers Erdos23Certificate89H8Group37.ranks Erdos23Certificate89H8Group37.ranksCorrect)

def lowerRows37 : List (Nat × GraphRow 25 7 89 89) :=
  lowerGroup37.group.plainRows.map fun (w,r) => (w,r.graphRow)

theorem score_eq37 (B : AdjMatrix 7) (symm : Symmetric B) (ts : List (RootTag 7))
    (ok : checkFootprintTags B 3 ts = true) (valid : checkTagLabels models3 ts = true) :
    score37 B ts = certifiedScore lowerRows37 B := by
  have auto : autos37 = compactRootLists (Erdos23Enumeration.matrix 3 0x1) 3 (Erdos23Enumeration.matrix 3 0x1) := by decide +kernel
  have separate := tag_model_separated models3 modelOK3 ts valid 0x1 (by decide +kernel)
  have indexed : indexed37 = denseCoefficient 128 32 vectors37 ranks37 :=
    funext fun a => funext (indexed_eq37 a)
  have sy : ∀ a b, orbitCoefficient autos37 indexed37 a b = orbitCoefficient autos37 indexed37 b a := by
    apply core_orbitCoeff_symm
    rw [indexed]
    exact core_denseCoeff_symm _ _ _ _
  unfold score37
  rw [core_halfOrbitGramRoots _ _ _ _ _ sy, indexed]
  trans fastOrbitBlock 25 B (Erdos23Enumeration.matrix 3 0x1)
    (listAveragedTwo (Erdos23Enumeration.matrix 3 0x1) (Erd23Core.denseCoefficient 128 32 vectors37 ranks37))
  · apply orbitGramRoots_tagged_eq (k := 3) 25 B 0x1 symm ts ok separate _ _
    funext a b
    rw [core_orbitCoeff (Erdos23Enumeration.matrix 3 0x1) autos37 auto, listAveragedTwo_eq]
  rw [← core_orbitGram 25 B (Erdos23Enumeration.matrix 3 0x1) autos37 auto
    (Erd23Core.denseCoefficient 128 32 vectors37 ranks37)]
  have reflected : (lowerGroup37.evaluate B (degreePrunedRootSource B 3 0x1)) =
      orbitGram 25 B (Erd23Core.matrix 3 0x1) autos37 (denseCoefficient 128 32 vectors37 ranks37) := by
    unfold lowerGroup37
    exact core_orbitGroupScore _ _ _ _ _ _ _ _ B _ symm autos37 auto
  rw [core_matrix] at reflected
  rw [← reflected]
  calc
    _ = cachedGroupedScoreExec B [⟨lowerGroup37.group, degreePrunedRootSource B 3 0x1⟩] := lowerGroup37.correct _ _
    _ = _ := by rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl

theorem promote37 (word : Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word FlagHosts7.masks7 witnesses = true)
    (verified : ∀ i : Fin FlagHosts7.masks7.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 FlagHosts7.masks7[i.val])) :
    Erdos23Certificate89H8Group37.group.evaluate (Erdos23Enumeration.matrix 8 word)
      (degreePrunedRootSource (Erdos23Enumeration.matrix 8 word) 3 0x1) =
        deletionLookupScore 7 scores witnesses := by
  let B := Erdos23Enumeration.matrix 8 word
  calc
    _ = cachedGroupedScoreExec B [⟨Erdos23Certificate89H8Group37.group.group, degreePrunedRootSource B 3 0x1⟩] := Erdos23Certificate89H8Group37.group.correct _ _
    _ = certifiedScore (lowerRows37.map fun (w,r) => (w,r.addHostVertex)) B := by
      rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl
    _ = _ := by
      rw [certifiedScore_addHostVertex]
      exact (deletionLookupScore_eq word FlagHosts7.masks7 scores witnesses (certifiedScore lowerRows37)
        (averageNumerator_relabel _) checked verified).symm

end Erdos23Certificate89H7Small
