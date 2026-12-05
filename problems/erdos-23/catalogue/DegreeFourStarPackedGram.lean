import DegreeFourStarDenseGram

/-! Use dense vectors as the coefficient data for nonnegative Gram rows. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23RegularEight

/-- The sparse rows underlying the dense flag vectors. -/
def unpackDenseGram (codes : List ℕ) (vectors : DenseMomentVectors) : GramRows :=
  vectors.map fun (weight, vector) => (weight, codes.zip vector.toList)

private theorem lookup_zip_eq_index (codes : List ℕ) (values : List ℤ) (i : ℕ)
    (size : values.length ≤ codes.length) :
    ((codes.zip values).lookup i).getD 0 = values[codes.idxOf i]?.getD 0 := by
  induction codes generalizing values with
  | nil => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)]
  | cons c codes ih =>
    cases values with
    | nil => simp
    | cons v values =>
      have size' : values.length ≤ codes.length := Nat.le_of_succ_le_succ size
      by_cases eq : i = c
      · subst i
        simp
      · have ne : (i == c) = false := beq_eq_false_iff_ne.mpr eq
        have reverse : (c == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
        simp [List.lookup, List.idxOf_cons, ne, reverse, ih values size']

/-- The array accessor agrees with the Gram entries decoded from the vectors. -/
theorem unpackDenseGram_coefficient (codes : List ℕ) (vectors : DenseMomentVectors)
    (size : vectors.all (fun v => decide (v.2.size ≤ codes.length)) = true)
    (rank : ℕ → ℕ) (agree : ∀ i, rank i = codes.idxOf i) :
    (fun a b => vectorCoefficient vectors (rank a) (rank b)) =
      gramCoeff (unpackDenseGram codes vectors) := by
  funext a b
  simp only [vectorCoefficient, gramCoeff, unpackDenseGram, List.map_map, Function.comp_def, agree]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w, vector⟩ mem
  have bound : vector.toList.length ≤ codes.length := by
    simpa only [Array.length_toList] using
      of_decide_eq_true (List.all_eq_true.mp size (w, vector) mem)
  rw [lookup_zip_eq_index codes vector.toList a bound, lookup_zip_eq_index codes vector.toList b bound]
  simp only [Array.getElem?_toList, mul_assoc]

end Erdos23Catalogue.DegreeFourStarCoverage
