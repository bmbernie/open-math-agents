import CertifiedBlockGroup

/-! Verify a Gram lookup table using dense vectors indexed by its live flag codes. -/

namespace Erdos23RegularEight

open Erdos23Enumeration

def indexedCoefficient {d : ℕ} (T : SparseMomentTable) (codes : Array ℕ)
    (a b : Fin d) : ℤ :=
  (T.values[codes[a.val]?.getD T.codes.length]?.getD #[])[
    codes[b.val]?.getD T.codes.length]?.getD 0

theorem indexedCoefficient_eq {d : ℕ} (T : SparseMomentTable) (codes : Array ℕ)
    (valid : ∀ i : Fin d, codes[i.val]?.getD T.codes.length = T.codes.idxOf i.val) :
    indexedCoefficient (d := d) T codes = T.coefficient := by
  funext a b
  simp only [indexedCoefficient, SparseMomentTable.coefficient, valid]

abbrev DenseMomentVectors := List (ℕ × Array ℤ)

def prepareVectors (codes : List ℕ) (rows : MomentBlockRows) : DenseMomentVectors :=
  rows.map fun (w, row) => (w, (codes.map fun a => (row.lookup a).getD 0).toArray)

def vectorCoefficient (vectors : DenseMomentVectors) (i j : ℕ) : ℤ :=
  (vectors.map fun (w, values) => (w : ℤ) * (values[i]?.getD 0) * (values[j]?.getD 0)).sum

def vectorIndexedCoefficient {d : ℕ} (codes : List ℕ) (vectors : DenseMomentVectors)
    (indices : Array ℕ) (a b : Fin d) : ℤ :=
  vectorCoefficient vectors (indices[a.val]?.getD codes.length) (indices[b.val]?.getD codes.length)

theorem vectorIndexedCoefficient_eq {d : ℕ} (codes : List ℕ) (rows : MomentBlockRows)
    (vectors : DenseMomentVectors) (checked : vectors = prepareVectors codes rows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes) (indices : Array ℕ)
    (valid : ∀ i : Fin d, indices[i.val]?.getD codes.length = codes.idxOf i.val) :
    vectorIndexedCoefficient (d := d) codes vectors indices = momentCoefficient rows := by
  funext a b
  simp only [vectorIndexedCoefficient, valid, checked, vectorCoefficient, prepareVectors,
    momentCoefficient, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨w, row⟩ hrow
  have get (c : ℕ) :
      ((codes.map fun x => (row.lookup x).getD 0).toArray[codes.idxOf c]?).getD 0 =
        (row.lookup c).getD 0 := by
    rw [List.getElem?_toArray, List.getElem?_map]
    by_cases hc : c ∈ codes
    · rw [List.getElem?_idxOf hc]
      rfl
    · have hn : row.lookup c = none := List.lookup_eq_none_iff.2 fun p hp =>
        bne_iff_ne.mpr fun e => hc (e ▸ covers (w, row) hrow p hp)
      simp [List.idxOf_eq_length hc, hn]
  simp only [Function.comp_apply, get a.val, get b.val]

private theorem vectorCoefficient_eq {d : ℕ} (codes : List ℕ) (rows : MomentBlockRows)
    (a b : Fin d) (ha : a.val ∈ codes) (hb : b.val ∈ codes) :
    vectorCoefficient (prepareVectors codes rows) (codes.idxOf a.val) (codes.idxOf b.val) =
      momentCoefficient rows a b := by
  unfold vectorCoefficient prepareVectors momentCoefficient
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨w, row⟩ _
  simp only [Function.comp_apply, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_idxOf ha, List.getElem?_idxOf hb, Option.map_some, Option.getD_some]

def checkPreparedTable (T : SparseMomentTable) (vectors : DenseMomentVectors) : Bool :=
  (List.range T.codes.length).all fun i =>
    (List.range T.codes.length).all fun j =>
      decide ((T.values[i]?.getD #[])[j]?.getD 0 = vectorCoefficient vectors i j)

theorem checkPreparedTable_eq {d : ℕ} (T : SparseMomentTable) (rows : MomentBlockRows)
    (vectors : DenseMomentVectors) (prepared : vectors = prepareVectors T.codes rows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (checked : checkPreparedTable T vectors = true) :
    T.coefficient (d := d) = momentCoefficient rows := by
  apply T.check rows covers
  intro a b ha hb
  have h := List.all_eq_true.mp checked _ (List.mem_range.mpr (List.idxOf_lt_length_iff.mpr ha))
  have h' := of_decide_eq_true (List.all_eq_true.mp h _
    (List.mem_range.mpr (List.idxOf_lt_length_iff.mpr hb)))
  rw [prepared, vectorCoefficient_eq T.codes rows a b ha hb] at h'
  exact h'

def checkedIndexedBlock {n h lo hi k r d : ℕ} (word : ℕ)
    (fit : k + 2 * r ≤ h) (bound : FlagCodeBound k r d) (rows : MomentBlockRows)
    (T : SparseMomentTable) (vectors : DenseMomentVectors)
    (prepared : vectors = prepareVectors T.codes rows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (checked : checkPreparedTable T vectors = true) (codes : Array ℕ)
    (valid : ∀ i : Fin d, codes[i.val]?.getD T.codes.length = T.codes.idxOf i.val) :
    EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows fit word rows⟩
  evaluate B roots := momentBlockExec n B roots bound (indexedCoefficient T codes)
  correct B roots := by
    rw [indexedCoefficient_eq T codes valid, checkPreparedTable_eq T rows vectors prepared covers checked]
    exact momentBlockExec_eq B roots fit bound rows

end Erdos23RegularEight
