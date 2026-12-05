import FlagReplayRankGramSymmetry

namespace Erd23Core

def checkRankCompositionAt (size : Nat) (left right target : Array Nat) (i : Nat) : Bool :=
  let j := right[i]?.getD size
  decide (j < size+1 ∧ target[i]?.getD size = left[j]?.getD size)

private theorem checkRankSign_comp (size : Nat) (left right target : Array Nat)
    (compatible : ∀ i < size+1, checkRankCompositionAt size left right target i = true)
    (row : Array Int) (s t : Int)
    (hs : checkRankSign size row left s = true)
    (ht : checkRankSign size row right t = true) :
    checkRankSign size row target (s*t) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have step := of_decide_eq_true (compatible i (List.mem_range.mp hi))
  have lhs := of_decide_eq_true (List.all_eq_true.mp hs _ (List.mem_range.mpr step.1))
  have rhs := of_decide_eq_true (List.all_eq_true.mp ht i hi)
  apply decide_eq_true
  rw [step.2, lhs, rhs, mul_assoc]

theorem checkAllRankSigns_comp (size : Nat) (left right target : Array Nat)
    (compatible : ∀ i < size+1, checkRankCompositionAt size left right target i = true)
    (vectors : List (Nat × Array Int))
    (hLeft : (vectors.all fun (_, row) =>
      checkRankSign size row left 1 || checkRankSign size row left (-1)) = true)
    (hRight : (vectors.all fun (_, row) =>
      checkRankSign size row right 1 || checkRankSign size row right (-1)) = true) :
    (vectors.all fun (_, row) =>
      checkRankSign size row target 1 || checkRankSign size row target (-1)) = true := by
  refine List.all_eq_true.mpr (fun ⟨w,row⟩ mem => Bool.or_eq_true_iff.mpr ?_)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hLeft (w,row) mem) with hs | hs <;>
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hRight (w,row) mem) with ht | ht
  · exact Or.inl (by simpa using checkRankSign_comp size left right target compatible row 1 1 hs ht)
  · exact Or.inr (by simpa using checkRankSign_comp size left right target compatible row 1 (-1) hs ht)
  · exact Or.inr (by simpa using checkRankSign_comp size left right target compatible row (-1) 1 hs ht)
  · exact Or.inl (by simpa using checkRankSign_comp size left right target compatible row (-1) (-1) hs ht)

theorem checkAllRankSigns_identity (size : Nat) (vectors : List (Nat × Array Int)) :
    (vectors.all fun (_, row) => checkRankSign size row (Array.range (size+1)) 1 ||
      checkRankSign size row (Array.range (size+1)) (-1)) = true := by
  refine List.all_eq_true.mpr (fun ⟨_,row⟩ _ => Bool.or_eq_true_iff.mpr (Or.inl ?_))
  apply List.all_eq_true.mpr
  intro i hi
  simp [List.mem_range.mp hi]

end Erd23Core

