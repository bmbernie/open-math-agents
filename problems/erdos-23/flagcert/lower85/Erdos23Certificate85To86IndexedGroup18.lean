import AggregateMomentTwoReplay
import Erdos23Certificate85To86CountedParts

namespace Erdos23Certificate85To86IndexedGroup18

open Erdos23Enumeration Erdos23Certificate85To86Counted
open Erdos23Certificate85To86Optimized

def coefficient (a b : ℕ) : ℤ :=
  table18.coefficient (Fin.ofNat 128 a) (Fin.ofNat 128 b)

def averaged := listAveragedTwo (matrix 3 0) coefficient

theorem averaged_eq : averaged = averagedTwoCoefficients (matrix 3 0) coefficient := by
  funext a b
  exact listAveragedTwo_eq _ _ a b

def indexedGroup : EvaluatedRootGroup 25 7 85 86 where
  group := Erdos23Certificate85To86Counted.group18.group
  evaluate B roots :=
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0) averaged
    else Erdos23Certificate85To86Counted.group18.evaluate B roots
  correct B roots := by
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0) averaged
      else Erdos23Certificate85To86Counted.group18.evaluate B roots) = _
    split
    · rename_i hs
      let table : CompactRootTable B 3 0 := ⟨compactRootLists B 3 (matrix 3 0), rfl⟩
      rw [aggregateMomentTwoOrbitBlockIndexed_eq,
        compactMomentTwoOrbitBlock_eq 25 hs table coefficient averaged averaged_eq,
        compactMomentTwoBlock_eq 25 B table roots codeBound_two_three]
      have identify (a : Fin 128) : Fin.ofNat 128 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      simp only [coefficient, identify]
      exact Erdos23Certificate85To86Optimized.group18.correct B roots
    · exact Erdos23Certificate85To86Counted.group18.correct B roots

def indexedScoreOne (word : ℕ) : ℤ :=
  let B := matrix 7 word
  indexedGroup.evaluate B (compactRootSource B 3 0)

set_option maxHeartbeats 0 in
theorem indexedScoreOne_eq (word : ℕ) : indexedScoreOne word = scoreOne word 18 := by
  let B := matrix 7 word
  have hs : ((Erdos23Certificate85To86Counted.compactCache B).drop 18).take 1 =
      [⟨Erdos23Certificate85To86Counted.group18, compactRootSource B 3 0⟩] := rfl
  change indexedGroup.evaluate B (compactRootSource B 3 0) =
    evaluateWithCache B (((Erdos23Certificate85To86Counted.compactCache B).drop 18).take 1)
  rw [hs]
  simp only [evaluateWithCache, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact (indexedGroup.correct B _).trans (Erdos23Certificate85To86Counted.group18.correct B _).symm

end Erdos23Certificate85To86IndexedGroup18
