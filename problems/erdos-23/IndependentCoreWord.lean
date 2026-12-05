import IndependentCoreMasks

/-! Encode a generated independent-block core in the standard triangular word. -/

namespace Erdos23Enumeration.IndependentCoreLayout

private def triangular (n : ℕ) : ℕ := n * (n - 1) / 2

private theorem triangular_succ (n : ℕ) : triangular (n + 1) = triangular n + n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide)]

private theorem triangular_mono : Monotone triangular :=
  monotone_nat_of_le_succ fun n => by rw [triangular_succ]; exact Nat.le_add_right _ _

private def upperEntry (h tailWord : ℕ) (profiles : List ℕ) (i j : ℕ) : Bool :=
  if j < h then false
  else if i < h then (listProfile profiles (j - h)).testBit i
  else adj tailWord (i - h) (j - h)

private def shiftedColumn (h tailWord : ℕ) (profiles : List ℕ) (j : ℕ) : ℕ :=
  (encodeMask (h + j) (fun i => upperEntry h tailWord profiles i (h + j))) <<<
    triangular (h + j)

def encodedCoreWord (h t tailWord : ℕ) (profiles : List ℕ) : ℕ :=
  ((List.range t).map (shiftedColumn h tailWord profiles)).foldr (· ||| ·) 0

private theorem shiftedColumn_bit (h tailWord : ℕ) (profiles : List ℕ) (k : ℕ)
    {i j : ℕ} (hij : i < j) :
    (shiftedColumn h tailWord profiles k).testBit (triangular j + i) =
      if h + k = j then upperEntry h tailWord profiles i j else false := by
  rw [shiftedColumn, Nat.testBit_shiftLeft, testBit_encodeMask]
  rcases lt_trichotomy (h+k) j with hlt | same | hgt
  · have bound := triangular_mono (show h+k+1 ≤ j by omega)
    rw [triangular_succ] at bound
    have falseBit : ¬ triangular j + i - triangular (h + k) < h + k := by omega
    simp [hlt.ne, falseBit]
  · rw [same]
    simp [hij]
  · have bound := triangular_mono (show j+1 ≤ h+k by omega)
    rw [triangular_succ] at bound
    have falseBit : ¬ triangular (h+k) ≤ triangular j + i := by omega
    simp [hgt.ne', falseBit]

private theorem encodedCoreWord_bit (h t tailWord : ℕ) (profiles : List ℕ)
    {i j : ℕ} (hij : i < j) (hj : j < h + t) :
    (encodedCoreWord h t tailWord profiles).testBit (triangular j + i) =
      upperEntry h tailWord profiles i j := by
  have off : (encodedCoreWord h t tailWord profiles).testBit (triangular j + i) = false ↔
      upperEntry h tailWord profiles i j = false := by
    rw [encodedCoreWord, foldOr_bit_false]
    constructor
    · intro all
      by_cases hJ : h ≤ j
      · have member : shiftedColumn h tailWord profiles (j-h) ∈
          (List.range t).map (shiftedColumn h tailWord profiles) :=
          List.mem_map.mpr ⟨j-h, List.mem_range.mpr (by omega), rfl⟩
        have actual := all _ member
        simpa only [shiftedColumn_bit _ _ _ _ hij, Nat.add_sub_of_le hJ, if_true] using actual
      · simp [upperEntry, Nat.lt_of_not_ge hJ]
    · intro off word represented
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp represented
      rw [shiftedColumn_bit h tailWord profiles k hij]
      split <;> simp_all
  cases a : (encodedCoreWord h t tailWord profiles).testBit (triangular j + i) <;>
    cases b : upperEntry h tailWord profiles i j <;> simp_all

private theorem adj_encodedCoreWord_of_lt (h t tailWord : ℕ) (profiles : List ℕ)
    {i j : ℕ} (hij : i < j) (hj : j < h + t) :
    adj (encodedCoreWord h t tailWord profiles) i j = upperEntry h tailWord profiles i j := by
  have pos : position i j = triangular j + i := by
    simp [position, triangular, max_eq_right hij.le, min_eq_left hij.le]
  simp only [adj, hij.ne, if_false, pos]
  exact encodedCoreWord_bit h t tailWord profiles hij hj

theorem matrix_encodedCoreWord (h t tailWord : ℕ) (profiles : List ℕ) :
    matrix (h+t) (encodedCoreWord h t tailWord profiles) =
      attachedCore (h := h) (matrix t tailWord) (fun j => listProfile profiles j.val) := by
  funext i j
  let split : (Fin h ⊕ Fin t) ≃ Fin (h+t) := finSumFinEquiv
  obtain ⟨i, rfl⟩ := split.surjective i
  obtain ⟨j, rfl⟩ := split.surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [split, attachedCore, Equiv.symm_apply_apply, matrix]
      change adj (encodedCoreWord _ _ _ _) i.val j.val = false
      rcases lt_trichotomy i.val j.val with hl | he | hr
      · rw [adj_encodedCoreWord_of_lt _ _ _ _ hl (by omega)]
        simp [upperEntry, j.isLt]
      · simp [adj, he]
      · rw [adj_symm _ i.val j.val, adj_encodedCoreWord_of_lt _ _ _ _ hr (by omega)]
        simp [upperEntry, i.isLt]
    | inr j =>
      simp only [split, attachedCore, Equiv.symm_apply_apply, matrix]
      change adj (encodedCoreWord _ _ _ _) i.val (h+j.val) = _
      rw [adj_encodedCoreWord_of_lt _ _ _ _ (by omega) (by omega)]
      simp [upperEntry, i.isLt]
  | inr i =>
    cases j with
    | inl j =>
      simp only [split, attachedCore, Equiv.symm_apply_apply, matrix]
      change adj (encodedCoreWord _ _ _ _) (h+i.val) j.val = _
      rw [adj_symm _ (h+i.val) j.val,
        adj_encodedCoreWord_of_lt _ _ _ _ (by omega) (by omega)]
      simp [upperEntry, j.isLt]
    | inr j =>
      simp only [split, attachedCore, Equiv.symm_apply_apply, matrix]
      change adj (encodedCoreWord _ _ _ _) (h+i.val) (h+j.val) = adj tailWord i.val j.val
      rcases lt_trichotomy i.val j.val with hl | he | hr
      · rw [adj_encodedCoreWord_of_lt _ _ _ _ (by omega) (by omega)]
        simp [upperEntry]
      · simp [adj, he]
      · rw [adj_symm _ (h+i.val) (h+j.val), adj_encodedCoreWord_of_lt _ _ _ _ (by omega) (by omega)]
        simp [upperEntry, adj_symm tailWord j.val i.val]

end Erdos23Enumeration.IndependentCoreLayout
