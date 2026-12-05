import GeneralGramReplay

namespace Erdos23Enumeration

open Finset

theorem codeBound_one (k : ℕ) : FlagCodeBound k 1 (2 ^ k) := by
  intro profiles A
  exact encodeMask_lt k _

theorem codeBound_two_three : FlagCodeBound 3 2 128 := by
  intro profiles A
  have h0 : profileCode (profiles 0) < 8 := encodeMask_lt 3 _
  have h1 : profileCode (profiles 1) < 8 := encodeMask_lt 3 _
  have ha : (A 0 1).toNat ≤ 1 := by cases A 0 1 <;> decide
  unfold smallFlagCode
  apply lt_of_le_of_lt (min_le_left _ _)
  change (profileCode (profiles 0) * 8 + profileCode (profiles 1)) * 2 + (A 0 1).toNat < 128
  omega

theorem codeBound_two_four : FlagCodeBound 4 2 512 := by
  intro profiles A
  have h0 : profileCode (profiles 0) < 16 := encodeMask_lt 4 _
  have h1 : profileCode (profiles 1) < 16 := encodeMask_lt 4 _
  have ha : (A 0 1).toNat ≤ 1 := by cases A 0 1 <;> decide
  unfold smallFlagCode
  apply lt_of_le_of_lt (min_le_left _ _)
  change (profileCode (profiles 0) * 16 + profileCode (profiles 1)) * 2 + (A 0 1).toNat < 512
  omega

private theorem graphCode_three_lt (A : AdjMatrix 3) : graphCode A < 8 := by
  have hf : List.finRange 3 = [0, 1, 2] := rfl
  cases h01 : A 0 1 <;> cases h02 : A 0 2 <;> cases h12 : A 1 2 <;>
    simp [graphCode, hf, position, h01, h02, h12]

private theorem orderedCode_three_lt (profiles : Fin 3 → Fin 1 → Bool) (A : AdjMatrix 3) :
    orderedFlagCode profiles A < 64 := by
  have hf : List.finRange 3 = [0,1,2] := rfl
  have h0 : profileCode (profiles 0) < 2 := encodeMask_lt 1 _
  have h1 : profileCode (profiles 1) < 2 := encodeMask_lt 1 _
  have h2 : profileCode (profiles 2) < 2 := encodeMask_lt 1 _
  have hA := graphCode_three_lt A
  unfold orderedFlagCode
  simp only [hf, List.foldl_cons, List.foldl_nil, pow_one, zero_mul, zero_add]
  change (((profileCode (profiles 0) * 2 + profileCode (profiles 1)) * 2) + profileCode (profiles 2)) * 8 + graphCode A < 64
  omega

theorem codeBound_three_one : FlagCodeBound 1 3 64 := by
  intro profiles A
  let _ := sampleFintype (Fin 3) 3
  have hl : flagCode profiles A ≤ orderedFlagCode profiles A := by
    unfold flagCode
    exact (Finset.inf'_le
      (f := fun p : Fin 3 ↪ Fin 3 => orderedFlagCode (profiles ∘ p) (sample A p))
      (mem_univ (Function.Embedding.refl (Fin 3))))
  exact (smallFlagCode_eq profiles A).symm ▸ hl.trans_lt (orderedCode_three_lt profiles A)

end Erdos23Enumeration


