import CertifiedGraphRows
import FastEmbedding
import FiniteMomentEvaluator

/-! Decode integer weights for rooted cut and moment certificates. -/

namespace Erdos23Enumeration

open Finset

def profileCode {k : ℕ} (profile : Fin k → Bool) : ℕ :=
  encodeMask k fun i => if hi : i < k then profile ⟨i, hi⟩ else false

def graphCode {n : ℕ} (A : AdjMatrix n) : ℕ :=
  ((List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if i.val < j.val && A i j then some (2 ^ position i.val j.val) else none).foldr (· ||| ·) 0

def orderedFlagCode {k r : ℕ} (profiles : Fin r → Fin k → Bool) (A : AdjMatrix r) : ℕ :=
  ((List.finRange r).foldl (fun p i => p * 2 ^ k + profileCode (profiles i)) 0) *
    2 ^ (r * (r - 1) / 2) + graphCode A

def flagCode {k r : ℕ} (profiles : Fin r → Fin k → Bool) (A : AdjMatrix r) : ℕ :=
  letI := sampleFintype (Fin r) r
  (univ : Finset (Fin r ↪ Fin r)).inf' ⟨Function.Embedding.refl _, mem_univ _⟩ fun p =>
    orderedFlagCode (profiles ∘ p) (sample A p)

def tableFlagWeight {k r : ℕ} (table : List (ℕ × ℤ))
    (profiles : Fin r → Fin k → Bool) (A : AdjMatrix r) : ℤ :=
  (table.lookup (flagCode profiles A)).getD 0

def GraphRow.ofCutCodes {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (rootGraph rootColors outerColors undecided : ℕ) : GraphRow n h lo hi :=
  GraphRow.ofCut fit rootGraph (fun i => rootColors.testBit i.val) fun profile =>
    let i := profileCode profile
    if undecided.testBit i then none else some (outerColors.testBit i)

def GraphRow.ofMomentTable {n h lo hi k r s : ℕ} (fit : k + s ≤ h) (word : ℕ)
    [Fintype (Erdos23Finite.Overlap (Fin r) (Fin r))]
    [∀ p : Erdos23Finite.Overlap (Fin r) (Fin r), Fintype (Erdos23Finite.Fresh p)]
    (positions : ∀ p : Erdos23Finite.Overlap (Fin r) (Fin r),
      (Fin r ⊕ Erdos23Finite.Fresh p) ↪ Fin s) (table : List (ℕ × ℤ)) :
    GraphRow n h lo hi :=
  GraphRow.ofMoment fit word positions (tableFlagWeight table)

def GraphRow.ofMomentCodes {n h lo hi k r : ℕ} (fit : k + 2 * r ≤ h) (word : ℕ)
    (table : List (ℕ × ℤ)) : GraphRow n h lo hi where
  order := k + 2 * r
  fits := fit
  raw := conditionedMomentExec n (le_refl (2 * r)) (rootMatches word) (tableFlagWeight table)
  nonnegative A _ :=
    sum_conditionedMomentExec_nonneg A (le_refl (2 * r)) (rootMatches word) (tableFlagWeight table)

end Erdos23Enumeration
