import CheckedCodeRanks

/-! Store the flags in code order so that their source tables share a representation. -/
namespace Erdos23Enumeration

open Erdos23RegularEight

/-- Read each vector as a lookup table using the same ordered list of flag codes. -/
def momentRowsFromVectors (codes : List ℕ) (vectors : DenseMomentVectors) : MomentBlockRows :=
  vectors.map fun (weight, values) => (weight, codes.zip values.toList)

theorem momentRowsFromVectors_covers (codes : List ℕ) (vectors : DenseMomentVectors) :
    ∀ row ∈ momentRowsFromVectors codes vectors, ∀ entry ∈ row.2, entry.1 ∈ codes := by
  intro row member entry contained
  obtain ⟨⟨w, a⟩, _, rfl⟩ := List.mem_map.mp member
  exact (List.of_mem_zip contained).1

private theorem zipLookup_order (codes : List ℕ) (values : List ℤ)
    (unique : codes.Nodup) (size : values.length = codes.length) :
    (codes.map fun a => ((codes.zip values).lookup a).getD 0) = values := by
  induction codes generalizing values with
  | nil => simpa using List.length_eq_zero_iff.mp (by simpa using size)
  | cons c cs ih =>
    cases values with
    | nil => simp at size
    | cons v vs =>
      have absent := (List.nodup_cons.mp unique).1
      have tail := (List.nodup_cons.mp unique).2
      have sameSize : vs.length = cs.length := by simpa using size
      simp only [List.zip_cons_cons, List.map_cons, List.lookup_cons, beq_self_eq_true,
        Option.getD_some, List.cons.injEq, true_and]
      calc
        _ = cs.map (fun a => ((cs.zip vs).lookup a).getD 0) := by
          apply List.map_congr_left
          intro a member
          have ne : a ≠ c := fun eq => absent (eq ▸ member)
          simp [beq_eq_false_iff_ne.mpr ne]
        _ = vs := ih vs tail sameSize

/-- Packing a flag table and reading the common codes restores the original vector. -/
theorem prepareVectors_momentRowsFromVectors (codes : List ℕ) (vectors : DenseMomentVectors)
    (unique : codes.Nodup) (sizes : ∀ vector ∈ vectors, vector.2.size = codes.length) :
    prepareVectors codes (momentRowsFromVectors codes vectors) = vectors := by
  unfold prepareVectors momentRowsFromVectors
  rw [List.map_map]
  conv_rhs => rw [← List.map_id vectors]
  apply List.map_congr_left
  rintro ⟨w, a⟩ member
  change (w, (codes.map fun c => ((codes.zip a.toList).lookup c).getD 0).toArray) = (w, a)
  have alen : a.toList.length = codes.length := by simpa using sizes (w,a) member
  rw [zipLookup_order codes a.toList unique alen, Array.toArray_toList]

end Erdos23Enumeration
