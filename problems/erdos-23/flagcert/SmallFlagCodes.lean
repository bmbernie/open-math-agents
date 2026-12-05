import FlagRowData

/-! Closed formulas for flag codes when there are at most two outer vertices. -/

namespace Erdos23Enumeration

open Finset

private def codeTwo (k left right : ℕ) (edge : Bool) : ℕ :=
  (left * 2 ^ k + right) * 2 + edge.toNat

private theorem orderedFlagCode_one {k : ℕ} (profiles : Fin 1 → Fin k → Bool)
    (A : AdjMatrix 1) : orderedFlagCode profiles A = profileCode (profiles 0) := by
  simp [orderedFlagCode, graphCode, show List.finRange 1 = [0] from rfl]

private theorem orderedFlagCode_two {k : ℕ} (profiles : Fin 2 → Fin k → Bool)
    (A : AdjMatrix 2) : orderedFlagCode profiles A =
      codeTwo k (profileCode (profiles 0)) (profileCode (profiles 1)) (A 0 1) := by
  cases ha : A 0 1 <;>
    simp [orderedFlagCode, graphCode, codeTwo, show List.finRange 2 = [0, 1] from rfl,
      position, ha]

private theorem flagCode_one {k : ℕ} (profiles : Fin 1 → Fin k → Bool) (A : AdjMatrix 1) :
    flagCode profiles A = profileCode (profiles 0) := by
  let _ := sampleFintype (Fin 1) 1
  unfold flagCode
  apply le_antisymm
  · simpa [orderedFlagCode_one] using
      (Finset.inf'_le (f := fun p : Fin 1 ↪ Fin 1 => orderedFlagCode (profiles ∘ p) (sample A p))
        (mem_univ (Function.Embedding.refl (Fin 1))))
  · apply Finset.le_inf'
    intro p _
    simp only [orderedFlagCode_one, Function.comp_apply, Subsingleton.elim (p 0) (0 : Fin 1)]
    exact le_rfl

private theorem flagCode_two {k : ℕ} (profiles : Fin 2 → Fin k → Bool) (A : AdjMatrix 2) :
    flagCode profiles A = min
      (codeTwo k (profileCode (profiles 0)) (profileCode (profiles 1)) (A 0 1))
      (codeTwo k (profileCode (profiles 1)) (profileCode (profiles 0)) (A 1 0)) := by
  let _ := sampleFintype (Fin 2) 2
  unfold flagCode
  apply le_antisymm
  · apply le_min
    · simpa [orderedFlagCode_two, sample] using
        (Finset.inf'_le (f := fun p : Fin 2 ↪ Fin 2 => orderedFlagCode (profiles ∘ p) (sample A p))
          (mem_univ (Function.Embedding.refl (Fin 2))))
    · simpa [orderedFlagCode_two, sample, Equiv.swap_apply_left, Equiv.swap_apply_right] using
        (Finset.inf'_le (f := fun p : Fin 2 ↪ Fin 2 => orderedFlagCode (profiles ∘ p) (sample A p))
          (mem_univ ((Equiv.swap (0 : Fin 2) 1).toEmbedding)))
  · apply Finset.le_inf'
    intro p _
    have hn : p 0 ≠ p 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (p.injective he)
    simp only [orderedFlagCode_two, Function.comp_apply, sample]
    have split2 (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp
    rcases split2 (p 0) with h0 | h0 <;> rcases split2 (p 1) with h1 | h1
    · exact (hn (h0.trans h1.symm)).elim
    · simp [h0, h1]
    · simp [h0, h1]
    · exact (hn (h0.trans h1.symm)).elim

/-- Evaluate the canonical flag code using direct formulas at small orders. -/
def smallFlagCode {k r : ℕ} (profiles : Fin r → Fin k → Bool) (A : AdjMatrix r) : ℕ :=
  match r with
  | 1 => profileCode (profiles 0)
  | 2 =>
    let left := profileCode (profiles 0)
    let right := profileCode (profiles 1)
    min (codeTwo k left right (A 0 1)) (codeTwo k right left (A 1 0))
  | _ => flagCode profiles A

theorem smallFlagCode_eq {k r : ℕ} (profiles : Fin r → Fin k → Bool) (A : AdjMatrix r) :
    smallFlagCode profiles A = flagCode profiles A := by
  rcases r with _ | _ | _ | r
  · rfl
  · simp [smallFlagCode, flagCode_one]
  · simp [smallFlagCode, flagCode_two]
  · rfl

theorem smallFlagCode_two_lt (profiles : Fin 2 → Fin 2 → Bool) (A : AdjMatrix 2) :
    smallFlagCode profiles A < 32 := by
  have left : profileCode (profiles 0) < 4 := encodeMask_lt 2 _
  have right : profileCode (profiles 1) < 4 := encodeMask_lt 2 _
  suffices codeTwo 2 (profileCode (profiles 0)) (profileCode (profiles 1)) (A 0 1) < 32 by
    exact (min_le_left _ _).trans_lt this
  unfold codeTwo
  cases A 0 1 <;> simp <;> omega

/-- Evaluate the same lookup using direct formulas for the small flag sizes. -/
def smallFlagWeight {k r : ℕ} (table : List (ℕ × ℤ))
    (profiles : Fin r → Fin k → Bool) (A : AdjMatrix r) : ℤ :=
  (table.lookup (smallFlagCode profiles A)).getD 0

theorem smallFlagWeight_eq {k r : ℕ} (table : List (ℕ × ℤ)) :
    smallFlagWeight (k := k) (r := r) table = tableFlagWeight table := by
  funext profiles A
  simp only [smallFlagWeight, tableFlagWeight, smallFlagCode_eq]

end Erdos23Enumeration
