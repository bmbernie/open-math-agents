import DegreeFourStarGramExec
import Erdos23RegularEightPreparedTable

/-! Index dense flag vectors without looking up the sparse entries for every host. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23RegularEight

def checkDenseRanks (codes : List ℕ) (ranks : Array ℕ) : Bool :=
  (codes.all fun c => decide (c < ranks.size)) &&
    (List.range ranks.size).all fun i => ranks[i]?.getD codes.length == codes.idxOf i

private theorem rank_eq {codes : List ℕ} {ranks : Array ℕ}
    (checked : checkDenseRanks codes ranks = true) (i : ℕ) :
    ranks[i]?.getD codes.length = codes.idxOf i := by
  simp only [checkDenseRanks, Bool.and_eq_true] at checked
  by_cases h : i < ranks.size
  · exact beq_iff_eq.mp (List.all_eq_true.mp checked.2 i (List.mem_range.mpr h))
  · have absent : i ∉ codes := fun mem => h (of_decide_eq_true (List.all_eq_true.mp checked.1 i mem))
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none, List.idxOf_eq_length absent]

def denseGramCoeff (codes : List ℕ) (vectors : DenseMomentVectors) (ranks : Array ℕ) (a b : ℕ) : ℤ :=
  vectorCoefficient vectors (ranks[a]?.getD codes.length) (ranks[b]?.getD codes.length)

theorem denseGramCoeffBy_eq (codes : List ℕ) (rows : GramRows) (vectors : DenseMomentVectors)
    (prepared : vectors = prepareVectors codes rows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes)
    (rank : ℕ → ℕ) (agree : ∀ i, rank i = codes.idxOf i) :
    (fun a b => vectorCoefficient vectors (rank a) (rank b)) = gramCoeff rows := by
  funext a b
  simp only [agree, prepared, vectorCoefficient, prepareVectors,
    gramCoeff, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨w, row⟩ hr
  have get (c : ℕ) :
      ((codes.map fun x => (row.lookup x).getD 0).toArray[codes.idxOf c]?).getD 0 =
        (row.lookup c).getD 0 := by
    rw [List.getElem?_toArray, List.getElem?_map]
    by_cases hc : c ∈ codes
    · rw [List.getElem?_idxOf hc]
      rfl
    · have no : row.lookup c = none := List.lookup_eq_none_iff.2 fun p hp =>
        bne_iff_ne.mpr fun e => hc (e ▸ covers (w, row) hr p hp)
      simp [List.idxOf_eq_length hc, no]
  simp only [get a, get b, mul_assoc]

theorem denseGramCoeff_eq (codes : List ℕ) (rows : GramRows) (vectors : DenseMomentVectors)
    (prepared : vectors = prepareVectors codes rows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes)
    (ranks : Array ℕ) (checkedRanks : checkDenseRanks codes ranks = true) :
    denseGramCoeff codes vectors ranks = gramCoeff rows :=
  denseGramCoeffBy_eq codes rows vectors prepared covers _ (rank_eq checkedRanks)

private theorem mark_testBit (codes : List ℕ) (i : ℕ) :
    (Erd23Core.mark codes).testBit i = codes.contains i := by
  induction codes with
  | nil => simp [Erd23Core.mark]
  | cons v tail ih =>
    change ((2 ^ v ||| Erd23Core.mark tail).testBit i) = _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, ih, List.contains_cons]
    by_cases h : v = i <;> simp [h, eq_comm (a := i)]

structure PackedGramRanks where
  width : ℕ
  present : ℕ
  ranks : ℕ

def PackedGramRanks.lookup (table : PackedGramRanks) (fallback i : ℕ) : ℕ :=
  if table.present.testBit i then (table.ranks >>> (table.width * i)) &&& (2 ^ table.width - 1)
  else fallback

def checkPackedGramRanks (table : PackedGramRanks) (codes : List ℕ) : Bool :=
  (table.present == Erd23Core.mark codes) &&
    codes.all (fun i => table.lookup codes.length i == codes.idxOf i)

theorem packedGramRanks_eq {table : PackedGramRanks} {codes : List ℕ}
    (checked : checkPackedGramRanks table codes = true) (i : ℕ) :
    table.lookup codes.length i = codes.idxOf i := by
  simp only [checkPackedGramRanks, Bool.and_eq_true, beq_iff_eq] at checked
  by_cases h : i ∈ codes
  · exact beq_iff_eq.mp (List.all_eq_true.mp checked.2 i h)
  · simp [PackedGramRanks.lookup, checked.1, mark_testBit, h]

theorem denseGramRows_covered (codes : List ℕ) (rows : GramRows)
    (checked : rows.all (fun r => r.2.all fun e => codes.contains e.1) = true) :
    ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes := by
  intro row hr entry he
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp checked row hr) entry he)

end Erdos23Catalogue.DegreeFourStarCoverage
