import GeneralGramReplay

/-! Verify a coefficient table only on flag codes that occur in its source rows. -/

namespace Erdos23Enumeration

structure SparseMomentTable where
  codes : List ℕ
  values : Array (Array ℤ)
  outerSize : values.size = codes.length
  innerSize : ∀ i : Fin values.size, values[i.val].size = codes.length

def SparseMomentTable.coefficient {d : ℕ} (T : SparseMomentTable) (a b : Fin d) : ℤ :=
  (T.values[T.codes.idxOf a.val]?.getD #[])[T.codes.idxOf b.val]?.getD 0

private theorem lookup_missing (a : ℕ) (entries : List (ℕ × ℤ))
    (h : a ∉ entries.map Prod.fst) : entries.lookup a = none := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨b, z⟩ := entry
    have hne : a ≠ b := fun he => h (by simp [he])
    have hrest : a ∉ rest.map Prod.fst := fun hm => h (by simp [hm])
    simp [List.lookup, beq_eq_false_iff_ne.mpr hne, ih hrest]

private theorem coefficient_missing_left {d : ℕ} (rows : MomentBlockRows) (a b : Fin d)
    (h : ∀ row ∈ rows, a.val ∉ row.2.map Prod.fst) : momentCoefficient rows a b = 0 := by
  induction rows with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨weight, table⟩ := entry
    have hn := lookup_missing a.val table (h (weight, table) (by simp))
    have hr := ih (fun entry he => h entry (List.mem_cons_of_mem _ he))
    simp [momentCoefficient, hn] at hr ⊢
    exact hr

private theorem coefficient_missing_right {d : ℕ} (rows : MomentBlockRows) (a b : Fin d)
    (h : ∀ row ∈ rows, b.val ∉ row.2.map Prod.fst) : momentCoefficient rows a b = 0 := by
  induction rows with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨weight, table⟩ := entry
    have hn := lookup_missing b.val table (h (weight, table) (by simp))
    have hr := ih (fun entry he => h entry (List.mem_cons_of_mem _ he))
    simp [momentCoefficient, hn] at hr ⊢
    exact hr

theorem SparseMomentTable.check {d : ℕ} (T : SparseMomentTable) (rows : MomentBlockRows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (within : ∀ a b : Fin d, a.val ∈ T.codes → b.val ∈ T.codes →
      T.coefficient a b = momentCoefficient rows a b) :
    T.coefficient = momentCoefficient (d := d) rows := by
  funext a b
  have missing (i : Fin d) (hi : i.val ∉ T.codes) :
      ∀ row ∈ rows, i.val ∉ row.2.map Prod.fst := by
    intro row hr him
    obtain ⟨entry, he, hvalue⟩ := List.mem_map.mp him
    exact hi (hvalue ▸ covers row hr entry he)
  by_cases ha : a.val ∈ T.codes
  · by_cases hb : b.val ∈ T.codes
    · exact within a b ha hb
    · rw [coefficient_missing_right rows a b (missing b hb)]
      have hi : T.codes.idxOf a.val < T.values.size := by
        rw [T.outerSize]
        exact List.idxOf_lt_length_iff.mpr ha
      have hj : T.codes.idxOf b.val = T.codes.length := List.idxOf_eq_length hb
      have hs := T.innerSize ⟨T.codes.idxOf a.val, hi⟩
      simp only [SparseMomentTable.coefficient, Array.getElem?_eq_getElem hi, Option.getD_some, hj]
      have hn : ¬ T.codes.length < T.values[T.codes.idxOf a.val].size := by rw [hs]; exact lt_irrefl _
      rw [Array.getElem?_eq_none (Nat.le_of_not_gt hn)]
      rfl
  · rw [coefficient_missing_left rows a b (missing a ha)]
    have hi : T.codes.idxOf a.val = T.codes.length := List.idxOf_eq_length ha
    have hn : ¬ T.codes.idxOf a.val < T.values.size := by rw [hi, T.outerSize]; exact lt_irrefl _
    simp [SparseMomentTable.coefficient, Array.getElem?_eq_none (Nat.le_of_not_gt hn)]

/-- Compute exactly the entries supported by the source rows. -/
def SparseMomentTable.insideOK (T : SparseMomentTable) (rows : MomentBlockRows)
    (d : ℕ) [NeZero d] : Bool :=
  T.codes.all fun a => T.codes.all fun b => decide
    (T.coefficient (Fin.ofNat d a) (Fin.ofNat d b) = momentCoefficient rows (Fin.ofNat d a) (Fin.ofNat d b))

theorem SparseMomentTable.checkInside {d : ℕ} [NeZero d] (T : SparseMomentTable)
    (rows : MomentBlockRows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (verified : T.insideOK rows d = true) : T.coefficient = momentCoefficient (d := d) rows := by
  apply T.check rows covers
  intro a b ha hb
  unfold SparseMomentTable.insideOK at verified
  have h := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 verified a.val ha) b.val hb)
  have fa : Fin.ofNat d a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have fb : Fin.ofNat d b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  simpa only [fa, fb] using h

end Erdos23Enumeration



