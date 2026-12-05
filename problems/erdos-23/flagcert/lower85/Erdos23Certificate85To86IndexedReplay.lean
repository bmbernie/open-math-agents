import Erdos23Certificate85To86CountedSlices
import Erdos23Certificate85To86IndexedGroup18

/-! Use the checked indexed Gram evaluator with the existing host score slices. -/

namespace Erdos23Certificate85To86IndexedReplay

open Erdos23Enumeration Erdos23Certificate85To86Counted
set_option maxHeartbeats 0
set_option maxRecDepth 12000

private def indexedMoment {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (T : SparseMomentTable) : ℤ :=
  let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
  if Symmetric B then
    aggregateMomentTwoOrbitBlockIndexed n B (matrix k word)
      (listAveragedTwo (matrix k word) (fun a b => T.coefficient (Fin.ofNat d a) (Fin.ofNat d b)))
  else momentBlockExec n B roots bound T.coefficient

private theorem indexedMoment_eq {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (T : SparseMomentTable) :
    indexedMoment n B roots bound T = momentBlockExec n B roots bound T.coefficient := by
  by_cases hs : Symmetric B
  · simp only [indexedMoment, if_pos hs]
    let rt : CompactRootTable B k word := ⟨compactRootLists B k (matrix k word), rfl⟩
    let coeff (a b : ℕ) := T.coefficient (Fin.ofNat d a) (Fin.ofNat d b)
    have havg : listAveragedTwo (matrix k word) coeff = averagedTwoCoefficients (matrix k word) coeff :=
      funext fun a => funext (listAveragedTwo_eq (matrix k word) coeff a)
    rw [aggregateMomentTwoOrbitBlockIndexed_eq,
      compactMomentTwoOrbitBlock_eq n hs rt coeff (listAveragedTwo (matrix k word) coeff) havg,
      compactMomentTwoBlock_eq n B rt roots bound]
    have identify (a : Fin d) : Fin.ofNat d a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    simp only [coeff, identify]
  · simp only [indexedMoment, if_neg hs]

def indexedGroup9 : EvaluatedRootGroup 25 7 85 86 where
  group := group9.group
  evaluate B roots := indexedMoment 25 B roots smallFlagCode_two_lt Erdos23Certificate85To86Optimized.table9
  correct B roots := by
    let chosen : RootSource B 2 1 := roots
    exact (indexedMoment_eq (k := 2) (d := 32) (word := 1) 25 B chosen smallFlagCode_two_lt
      Erdos23Certificate85To86Optimized.table9).trans (Erdos23Certificate85To86Optimized.group9.correct B chosen)

def indexedGroup13 : EvaluatedRootGroup 25 7 85 86 where
  group := group13.group
  evaluate B roots := indexedMoment 25 B roots smallFlagCode_two_lt Erdos23Certificate85To86Optimized.table13
  correct B roots := by
    let chosen : RootSource B 2 0 := roots
    exact (indexedMoment_eq (k := 2) (d := 32) (word := 0) 25 B chosen smallFlagCode_two_lt
      Erdos23Certificate85To86Optimized.table13).trans (Erdos23Certificate85To86Optimized.group13.correct B chosen)

def indexedGroup14 : EvaluatedRootGroup 25 7 85 86 where
  group := group14.group
  evaluate B roots := indexedMoment 25 B roots codeBound_two_three Erdos23Certificate85To86Optimized.table14
  correct B roots := by
    let chosen : RootSource B 3 1 := roots
    exact (indexedMoment_eq (k := 3) (d := 128) (word := 1) 25 B chosen codeBound_two_three
      Erdos23Certificate85To86Optimized.table14).trans (Erdos23Certificate85To86Optimized.group14.correct B chosen)

def indexedGroup17 : EvaluatedRootGroup 25 7 85 86 where
  group := group17.group
  evaluate B roots := indexedMoment 25 B roots codeBound_two_three Erdos23Certificate85To86Optimized.table17
  correct B roots := by
    let chosen : RootSource B 3 3 := roots
    exact (indexedMoment_eq (k := 3) (d := 128) (word := 3) 25 B chosen codeBound_two_three
      Erdos23Certificate85To86Optimized.table17).trans (Erdos23Certificate85To86Optimized.group17.correct B chosen)

def indexedCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 85 86) :=
  [⟨group0, compactRootSource B 5 0⟩, ⟨group1, compactRootSource B 5 12⟩, ⟨group2, compactRootSource B 5 11⟩, ⟨group3, compactRootSource B 5 13⟩, ⟨group4, compactRootSource B 5 75⟩, ⟨group5, compactRootSource B 5 86⟩, ⟨group6, compactRootSource B 5 94⟩, ⟨group7, compactRootSource B 5 222⟩, ⟨group8, compactRootSource B 0 0⟩, ⟨indexedGroup9, compactRootSource B 2 1⟩, ⟨group10, compactRootSource B 5 1⟩, ⟨group11, compactRootSource B 5 77⟩, ⟨group12, compactRootSource B 5 236⟩, ⟨indexedGroup13, compactRootSource B 2 0⟩, ⟨indexedGroup14, compactRootSource B 3 1⟩, ⟨group15, compactRootSource B 5 3⟩, ⟨group16, compactRootSource B 5 30⟩, ⟨indexedGroup17, compactRootSource B 3 3⟩, ⟨Erdos23Certificate85To86IndexedGroup18.indexedGroup, compactRootSource B 3 0⟩, ⟨group19, compactRootSource B 5 13⟩, ⟨group20, compactRootSource B 5 30⟩, ⟨group21, compactRootSource B 5 94⟩, ⟨group22, compactRootSource B 5 236⟩, ⟨group23, compactRootSource B 5 222⟩, ⟨group24, compactRootSource B 5 76⟩, ⟨group25, compactRootSource B 5 86⟩, ⟨group26, compactRootSource B 5 76⟩]

private theorem indexedGroupData (B : AdjMatrix 7) :
    ((indexedCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 85 86)) =
      ((compactCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 85 86)) :=
  rfl

def indexedScore (word : ℕ) : ℤ :=
  evaluateWithCache (matrix 7 word) (indexedCache (matrix 7 word))

theorem indexedScore_eq (word : ℕ) : indexedScore word = compactScore word := by
  simp only [indexedScore, compactScore, evaluateWithCache_eq, indexedGroupData]

def indexedChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((indexedCache B).drop (3 * i)).take 3)

def indexedOne (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((indexedCache B).drop i).take 1)

theorem indexedChunk_eq (word i : ℕ) : indexedChunk word i = scoreChunk word i := by
  simp only [indexedChunk, scoreChunk, chunk, evaluateWithCache_eq,
    List.map_take, List.map_drop, indexedGroupData]

theorem indexedOne_eq (word i : ℕ) : indexedOne word i = scoreOne word i := by
  simp only [indexedOne, scoreOne, evaluateWithCache_eq,
    List.map_take, List.map_drop, indexedGroupData]

end Erdos23Certificate85To86IndexedReplay
