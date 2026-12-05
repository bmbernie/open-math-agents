import Erdos23Certificate89H7SmallProof29
import Erdos23Certificate89H7SmallProof37
import Erdos23Certificate89H7SmallProof48
import Erdos23Certificate89H7SmallProof49
import Erdos23Certificate89H7SmallProof51

namespace Erdos23Certificate89H7Small
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem promoteSubset29 (word : Nat) (models : Array Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word models witnesses = true)
    (verified : ∀ i : Fin models.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows29 (Erdos23Enumeration.matrix 7 models[i.val])) :
    Erdos23Certificate89H8Group29.group.evaluate (Erdos23Enumeration.matrix 8 word)
      (degreePrunedRootSource (Erdos23Enumeration.matrix 8 word) 3 0x3) =
        deletionLookupScore 7 scores witnesses := by
  let B := Erdos23Enumeration.matrix 8 word
  calc
    _ = cachedGroupedScoreExec B [⟨Erdos23Certificate89H8Group29.group.group, degreePrunedRootSource B 3 0x3⟩] := Erdos23Certificate89H8Group29.group.correct _ _
    _ = certifiedScore (lowerRows29.map fun (w,r) => (w,r.addHostVertex)) B := by
      rw [cachedGroupedScoreExec_eq, groupedScoreExec_eq] <;> rfl
    _ = _ := by
      rw [certifiedScore_addHostVertex]
      exact (deletionLookupScore_eq word models scores witnesses (certifiedScore lowerRows29)
        (averageNumerator_relabel _) checked verified).symm

theorem promoteSubset37 (word : Nat) (models : Array Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word models witnesses = true)
    (verified : ∀ i : Fin models.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows37 (Erdos23Enumeration.matrix 7 models[i.val])) :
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
      exact (deletionLookupScore_eq word models scores witnesses (certifiedScore lowerRows37)
        (averageNumerator_relabel _) checked verified).symm

theorem promoteSubset48 (word : Nat) (models : Array Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word models witnesses = true)
    (verified : ∀ i : Fin models.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows48 (Erdos23Enumeration.matrix 7 models[i.val])) :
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
      exact (deletionLookupScore_eq word models scores witnesses (certifiedScore lowerRows48)
        (averageNumerator_relabel _) checked verified).symm

theorem promoteSubset49 (word : Nat) (models : Array Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word models witnesses = true)
    (verified : ∀ i : Fin models.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows49 (Erdos23Enumeration.matrix 7 models[i.val])) :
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
      exact (deletionLookupScore_eq word models scores witnesses (certifiedScore lowerRows49)
        (averageNumerator_relabel _) checked verified).symm

theorem promoteSubset51 (word : Nat) (models : Array Nat) (witnesses : Array (Nat × Nat)) (scores : Array Int)
    (checked : checkDeletionWords (h := 7) word models witnesses = true)
    (verified : ∀ i : Fin models.size, scores[i.val]?.getD 0 =
      certifiedScore lowerRows51 (Erdos23Enumeration.matrix 7 models[i.val])) :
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
      exact (deletionLookupScore_eq word models scores witnesses (certifiedScore lowerRows51)
        (averageNumerator_relabel _) checked verified).symm

end Erdos23Certificate89H7Small
