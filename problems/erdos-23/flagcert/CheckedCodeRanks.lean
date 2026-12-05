import Erdos23RegularEightPreparedTable

/-! Check a dense rank table by reading its two inverse directions. -/
namespace Erdos23Enumeration

def checkRankSource (d : ℕ) (codes : List ℕ) (ranks : Array ℕ) (i : ℕ) : Bool :=
  (ranks[(codes.toArray[i]?.getD d)]?.getD codes.length) == i

def checkRankTarget (d : ℕ) (codes : List ℕ) (ranks : Array ℕ) (a : ℕ) : Bool :=
  let r := ranks[a]?.getD codes.length
  r == codes.length || codes.toArray[r]?.getD d == a

/-- Check code and rank lookups in both directions without scanning the code list for every rank. -/
def checkCodeRanks (d : ℕ) (codes : List ℕ) (ranks : Array ℕ) : Bool :=
  (List.range codes.length).all (checkRankSource d codes ranks) &&
    (List.range d).all (checkRankTarget d codes ranks)

theorem checkCodeRanks_of_parts (d : ℕ) (codes : List ℕ) (ranks : Array ℕ)
    (left : ∀ i, i < codes.length → checkRankSource d codes ranks i = true)
    (right : ∀ i, i < d → checkRankTarget d codes ranks i = true) :
    checkCodeRanks d codes ranks = true := by
  simp only [checkCodeRanks, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨left, right⟩

/-- Check a range of natural-number inputs independently. -/
def checkIndexWindow (test : ℕ → Bool) (first count : ℕ) : Bool :=
  (List.range count).all fun off => test (first + off)

theorem checkIndexWindow_at (test : ℕ → Bool) (first count : ℕ) {i : ℕ}
    (checked : checkIndexWindow test first count = true) (lower : first ≤ i)
    (upper : i < first + count) : test i = true := by
  have inside : i - first < count := by omega
  have reduce : first + (i - first) = i := by omega
  simpa only [reduce] using List.all_eq_true.mp checked (i - first) (List.mem_range.mpr inside)

theorem checkCodeRanks_eq (d : ℕ) (codes : List ℕ) (ranks : Array ℕ)
    (checked : checkCodeRanks d codes ranks = true) (a : Fin d) :
    ranks[a.val]?.getD codes.length = codes.idxOf a.val := by
  let rank (i : ℕ) := ranks[i]?.getD codes.length
  simp only [checkCodeRanks, Bool.and_eq_true] at checked
  change rank a.val = codes.idxOf a.val
  by_cases member : a.val ∈ codes
  · have index := List.idxOf_lt_length_iff.mpr member
    have entry := beq_iff_eq.mp (List.all_eq_true.mp checked.1 (codes.idxOf a.val)
      (List.mem_range.mpr index))
    simpa only [List.getElem?_toArray, List.getElem?_idxOf member, Option.getD_some, rank] using entry
  · rw [List.idxOf_eq_length member]
    have entry := List.all_eq_true.mp checked.2 a.val (List.mem_range.mpr a.isLt)
    simp only [checkRankTarget, Bool.or_eq_true, beq_iff_eq] at entry
    rcases entry with done | matchCode
    · exact done
    · change codes.toArray[rank a.val]?.getD d = a.val at matchCode
      by_cases bound : rank a.val < codes.length
      · have read : codes[rank a.val] = a.val := by
          simpa only [List.getElem?_toArray, List.getElem?_eq_getElem bound, Option.getD_some] using matchCode
        exact False.elim (member (read ▸ List.getElem_mem bound))
      · have missing : codes.toArray[rank a.val]? = none := Array.getElem?_eq_none
          (by simpa only [List.size_toArray] using Nat.le_of_not_gt bound)
        rw [missing, Option.getD_none] at matchCode
        exact False.elim (a.isLt.ne matchCode.symm)

theorem checkCodeRanks_nodup (d : ℕ) (codes : List ℕ) (ranks : Array ℕ)
    (checked : checkCodeRanks d codes ranks = true) : codes.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  simp only [checkCodeRanks, Bool.and_eq_true] at checked
  have read (i : Fin codes.length) : ranks[codes.get i]?.getD codes.length = i.val := by
    simpa only [List.getElem?_toArray, List.getElem?_eq_getElem i.isLt, Option.getD_some,
      List.get_eq_getElem] using beq_iff_eq.mp
      (List.all_eq_true.mp checked.1 i.val (List.mem_range.mpr i.isLt))
  intro i j hij
  apply Fin.ext
  rw [← read i, ← read j, hij]

end Erdos23Enumeration
