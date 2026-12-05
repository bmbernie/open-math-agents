import Erdos23Certificate85To86CountedSlices
import AggregateMomentTwoReplay
import Erdos23RegularEightPreparedTable

/-! Use the checked indexed Gram evaluator with the existing host score slices. -/

namespace Erdos23Certificate85To86PackedReplay

open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate85To86Counted
set_option maxHeartbeats 0
set_option maxRecDepth 12000

private def indexedMoment {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (coefficient : Fin d → Fin d → ℤ) : ℤ :=
  let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
  if Symmetric B then
    aggregateMomentTwoOrbitBlockIndexed n B (matrix k word)
      (listAveragedTwo (matrix k word) (fun a b => coefficient (Fin.ofNat d a) (Fin.ofNat d b)))
  else momentBlockExec n B roots bound coefficient

private theorem indexedMoment_eq {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (coefficient : Fin d → Fin d → ℤ) :
    indexedMoment n B roots bound coefficient = momentBlockExec n B roots bound coefficient := by
  by_cases hs : Symmetric B
  · simp only [indexedMoment, if_pos hs]
    let rt : CompactRootTable B k word := ⟨compactRootLists B k (matrix k word), rfl⟩
    let coeff (a b : ℕ) := coefficient (Fin.ofNat d a) (Fin.ofNat d b)
    have havg : listAveragedTwo (matrix k word) coeff = averagedTwoCoefficients (matrix k word) coeff :=
      funext fun a => funext (listAveragedTwo_eq (matrix k word) coeff a)
    rw [aggregateMomentTwoOrbitBlockIndexed_eq,
      compactMomentTwoOrbitBlock_eq n hs rt coeff (listAveragedTwo (matrix k word) coeff) havg,
      compactMomentTwoBlock_eq n B rt roots bound]
    have identify (a : Fin d) : Fin.ofNat d a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    simp only [coeff, identify]
  · simp only [indexedMoment, if_neg hs]

def ranks9 : Array ℕ := #[0, 1, 2, 3, 4, 5, 10, 10, 10, 10, 6, 10, 7, 8, 10, 10, 10, 10, 10, 10, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]

theorem ranks9_eq (a : Fin 32) : ranks9[a.val]?.getD Erdos23Certificate85To86Optimized.table9.codes.length =
    Erdos23Certificate85To86Optimized.table9.codes.idxOf a.val := by
  fin_cases a <;> decide +kernel

def indexedGroup9 : EvaluatedRootGroup 25 7 85 86 where
  group := Erdos23Certificate85To86Counted.group9.group
  evaluate B roots := indexedMoment 25 B roots smallFlagCode_two_lt (indexedCoefficient Erdos23Certificate85To86Optimized.table9 ranks9)
  correct B roots := by
    let chosen : RootSource B 2 1 := roots
    have prep := indexedMoment_eq (k := 2) (d := 32) (word := 1) 25 B chosen smallFlagCode_two_lt
      (indexedCoefficient Erdos23Certificate85To86Optimized.table9 ranks9)
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table9 ranks9 ranks9_eq] at prep
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table9 ranks9 ranks9_eq]
    exact prep.trans (Erdos23Certificate85To86Optimized.group9.correct B chosen)

def ranks13 : Array ℕ := #[8, 8, 0, 1, 2, 3, 8, 8, 8, 8, 4, 8, 8, 8, 5, 8, 8, 8, 8, 8, 6, 8, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]

theorem ranks13_eq (a : Fin 32) : ranks13[a.val]?.getD Erdos23Certificate85To86Optimized.table13.codes.length =
    Erdos23Certificate85To86Optimized.table13.codes.idxOf a.val := by
  fin_cases a <;> decide +kernel

def indexedGroup13 : EvaluatedRootGroup 25 7 85 86 where
  group := Erdos23Certificate85To86Counted.group13.group
  evaluate B roots := indexedMoment 25 B roots smallFlagCode_two_lt (indexedCoefficient Erdos23Certificate85To86Optimized.table13 ranks13)
  correct B roots := by
    let chosen : RootSource B 2 0 := roots
    have prep := indexedMoment_eq (k := 2) (d := 32) (word := 0) 25 B chosen smallFlagCode_two_lt
      (indexedCoefficient Erdos23Certificate85To86Optimized.table13 ranks13)
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table13 ranks13 ranks13_eq] at prep
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table13 ranks13 ranks13_eq]
    exact prep.trans (Erdos23Certificate85To86Optimized.group13.correct B chosen)

def ranks14 : Array ℕ := #[0, 1, 2, 3, 4, 5, 32, 32, 6, 7, 8, 9, 10, 11, 32, 32, 32, 32, 12, 32, 13, 14, 32, 32, 15, 16, 17, 32, 18, 19, 32, 32, 32, 32, 32, 32, 20, 32, 32, 32, 21, 22, 23, 24, 25, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 26, 32, 27, 32, 28, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 29, 32, 30, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32]

theorem ranks14_eq (a : Fin 128) : ranks14[a.val]?.getD Erdos23Certificate85To86Optimized.table14.codes.length =
    Erdos23Certificate85To86Optimized.table14.codes.idxOf a.val := by
  fin_cases a <;> decide +kernel

def indexedGroup14 : EvaluatedRootGroup 25 7 85 86 where
  group := Erdos23Certificate85To86Counted.group14.group
  evaluate B roots := indexedMoment 25 B roots codeBound_two_three (indexedCoefficient Erdos23Certificate85To86Optimized.table14 ranks14)
  correct B roots := by
    let chosen : RootSource B 3 1 := roots
    have prep := indexedMoment_eq (k := 3) (d := 128) (word := 1) 25 B chosen codeBound_two_three
      (indexedCoefficient Erdos23Certificate85To86Optimized.table14 ranks14)
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table14 ranks14 ranks14_eq] at prep
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table14 ranks14 ranks14_eq]
    exact prep.trans (Erdos23Certificate85To86Optimized.group14.correct B chosen)

def ranks17 : Array ℕ := #[0, 1, 2, 3, 4, 5, 24, 24, 6, 7, 24, 24, 8, 9, 24, 24, 24, 24, 10, 24, 11, 12, 24, 24, 13, 14, 24, 24, 15, 16, 24, 24, 24, 24, 24, 24, 17, 24, 24, 24, 18, 19, 24, 24, 20, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 21, 24, 24, 24, 22, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 23, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]

theorem ranks17_eq (a : Fin 128) : ranks17[a.val]?.getD Erdos23Certificate85To86Optimized.table17.codes.length =
    Erdos23Certificate85To86Optimized.table17.codes.idxOf a.val := by
  fin_cases a <;> decide +kernel

def indexedGroup17 : EvaluatedRootGroup 25 7 85 86 where
  group := Erdos23Certificate85To86Counted.group17.group
  evaluate B roots := indexedMoment 25 B roots codeBound_two_three (indexedCoefficient Erdos23Certificate85To86Optimized.table17 ranks17)
  correct B roots := by
    let chosen : RootSource B 3 3 := roots
    have prep := indexedMoment_eq (k := 3) (d := 128) (word := 3) 25 B chosen codeBound_two_three
      (indexedCoefficient Erdos23Certificate85To86Optimized.table17 ranks17)
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table17 ranks17 ranks17_eq] at prep
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table17 ranks17 ranks17_eq]
    exact prep.trans (Erdos23Certificate85To86Optimized.group17.correct B chosen)

def ranks18 : Array ℕ := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 50, 50, 16, 50, 17, 18, 19, 50, 20, 21, 22, 50, 23, 24, 25, 50, 50, 50, 50, 50, 26, 50, 27, 50, 28, 29, 30, 31, 32, 50, 33, 50, 50, 50, 50, 50, 50, 50, 34, 50, 35, 36, 37, 50, 38, 50, 39, 50, 50, 50, 50, 50, 50, 50, 50, 50, 40, 50, 41, 50, 42, 50, 43, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 44, 50, 45, 50, 46, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 47, 50, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 49, 50]

theorem ranks18_eq (a : Fin 128) : ranks18[a.val]?.getD Erdos23Certificate85To86Optimized.table18.codes.length =
    Erdos23Certificate85To86Optimized.table18.codes.idxOf a.val := by
  fin_cases a <;> decide +kernel

def indexedGroup18 : EvaluatedRootGroup 25 7 85 86 where
  group := Erdos23Certificate85To86Counted.group18.group
  evaluate B roots := indexedMoment 25 B roots codeBound_two_three (indexedCoefficient Erdos23Certificate85To86Optimized.table18 ranks18)
  correct B roots := by
    let chosen : RootSource B 3 0 := roots
    have prep := indexedMoment_eq (k := 3) (d := 128) (word := 0) 25 B chosen codeBound_two_three
      (indexedCoefficient Erdos23Certificate85To86Optimized.table18 ranks18)
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table18 ranks18 ranks18_eq] at prep
    rw [indexedCoefficient_eq Erdos23Certificate85To86Optimized.table18 ranks18 ranks18_eq]
    exact prep.trans (Erdos23Certificate85To86Optimized.group18.correct B chosen)

def indexedCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 85 86) :=
  [⟨group0, compactRootSource B 5 0⟩, ⟨group1, compactRootSource B 5 12⟩, ⟨group2, compactRootSource B 5 11⟩, ⟨group3, compactRootSource B 5 13⟩, ⟨group4, compactRootSource B 5 75⟩, ⟨group5, compactRootSource B 5 86⟩, ⟨group6, compactRootSource B 5 94⟩, ⟨group7, compactRootSource B 5 222⟩, ⟨group8, compactRootSource B 0 0⟩, ⟨indexedGroup9, compactRootSource B 2 1⟩, ⟨group10, compactRootSource B 5 1⟩, ⟨group11, compactRootSource B 5 77⟩, ⟨group12, compactRootSource B 5 236⟩, ⟨indexedGroup13, compactRootSource B 2 0⟩, ⟨indexedGroup14, compactRootSource B 3 1⟩, ⟨group15, compactRootSource B 5 3⟩, ⟨group16, compactRootSource B 5 30⟩, ⟨indexedGroup17, compactRootSource B 3 3⟩, ⟨indexedGroup18, compactRootSource B 3 0⟩, ⟨group19, compactRootSource B 5 13⟩, ⟨group20, compactRootSource B 5 30⟩, ⟨group21, compactRootSource B 5 94⟩, ⟨group22, compactRootSource B 5 236⟩, ⟨group23, compactRootSource B 5 222⟩, ⟨group24, compactRootSource B 5 76⟩, ⟨group25, compactRootSource B 5 86⟩, ⟨group26, compactRootSource B 5 76⟩]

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

end Erdos23Certificate85To86PackedReplay
