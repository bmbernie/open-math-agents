import IndependentCoreLayout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.ChainOfFn

/-! Executable compatible-profile choices for a partial core assignment. -/

namespace Erdos23Enumeration.IndependentCoreLayout

open Finset

def maskWeight (h mask : ℕ) : ℕ :=
  (List.ofFn fun i : Fin h => (mask.testBit i.val).toNat).sum

theorem maskWeight_eq (h mask : ℕ) : maskWeight h mask = ∑ i : Fin h, (mask.testBit i.val).toNat :=
  List.sum_ofFn

theorem maskWeight_le_width (h mask : ℕ) : maskWeight h mask ≤ h := by
  rw [maskWeight_eq]
  calc
    _ ≤ ∑ _i : Fin h, 1 := sum_le_sum fun i _ => by cases mask.testBit i.val <;> decide
    _ = h := by simp

theorem maskWeight_le_of_bits {h a b : ℕ}
    (included : ∀ i : Fin h, a.testBit i.val = true → b.testBit i.val = true) :
    maskWeight h a ≤ maskWeight h b := by
  rw [maskWeight_eq, maskWeight_eq]
  apply sum_le_sum
  intro i _
  cases h : a.testBit i.val
  · simp
  · simp [included i h]

private def smallMaskWeight (table mask : ℕ) : ℕ :=
  (table >>> (3 * mask)) % 8

/-- Packed weights for the two profile widths in the sharp core search. -/
def maskWeightFast (h mask : ℕ) : ℕ :=
  if h = 4 then smallMaskWeight 0x8da691691448 (mask % 16)
  else if h = 6 then smallMaskWeight
    0xd6cb23b238dab238da8da691b238da8da6918da691691448 (mask % 64)
  else maskWeight h mask

private theorem maskWeight_mod (h mask : ℕ) :
    maskWeight h (mask % 2^h) = maskWeight h mask := by
  rw [maskWeight_eq, maskWeight_eq]
  apply sum_congr rfl
  intro i _
  simp [Nat.testBit_mod_two_pow, i.isLt]

private theorem smallMaskWeight_four :
    ∀ m : Fin 16, smallMaskWeight 0x8da691691448 m.val = maskWeight 4 m.val := by
  decide +kernel

private theorem smallMaskWeight_six :
    ∀ m : Fin 64,
      smallMaskWeight 0xd6cb23b238dab238da8da691b238da8da6918da691691448 m.val = maskWeight 6 m.val := by
  decide +kernel

theorem maskWeightFast_eq (h mask : ℕ) : maskWeightFast h mask = maskWeight h mask := by
  by_cases h4 : h = 4
  · subst h
    exact (smallMaskWeight_four ⟨mask % 16, Nat.mod_lt _ (by decide)⟩).trans (maskWeight_mod 4 mask)
  · by_cases h6 : h = 6
    · subst h
      exact (smallMaskWeight_six ⟨mask % 64, Nat.mod_lt _ (by decide)⟩).trans (maskWeight_mod 6 mask)
    · simp [maskWeightFast, h4, h6]

def listProfile (profiles : List ℕ) (j : ℕ) : ℕ :=
  profiles[j]?.getD 0

theorem listProfile_take_of_lt {t : ℕ} (profiles : Fin t → ℕ) {k : ℕ} (j : Fin t)
    (hj : j.val < k) : listProfile ((List.ofFn profiles).take k) j.val = profiles j := by
  simp [listProfile, List.getElem?_take_of_lt hj, j.isLt]

theorem listProfile_take_of_le {t : ℕ} (profiles : Fin t → ℕ) {k : ℕ} (j : Fin t)
    (hj : k ≤ j.val) : listProfile ((List.ofFn profiles).take k) j.val = 0 := by
  simp [listProfile, List.getElem?_take_eq_none hj]

def occupiedBits {t : ℕ} (tail : AdjMatrix t) (current : List ℕ) (j : Fin t) : ℕ :=
  ((List.finRange t).map fun k => if tail j k then listProfile current k.val else 0).foldr
    (· ||| ·) 0

def availableBits {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (current : List ℕ) (j : Fin t) : ℕ :=
  encodeMask h (fun _ => true) ^^^ occupiedBits tail current j

theorem foldOr_bit_false (words : List ℕ) (i : ℕ) :
    (words.foldr (· ||| ·) 0).testBit i = false ↔ ∀ w ∈ words, w.testBit i = false := by
  induction words with
  | nil => simp
  | cons w words ih => simp [Nat.testBit_or, ih]

theorem occupiedBits_bit_false {t : ℕ} (tail : AdjMatrix t) (current : List ℕ) (j : Fin t)
    (i : ℕ) : (occupiedBits tail current j).testBit i = false ↔
      ∀ k : Fin t, tail j k = true → (listProfile current k.val).testBit i = false := by
  rw [occupiedBits, foldOr_bit_false]
  constructor
  · intro falseBits k adj
    apply falseBits
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, by simp [adj]⟩
  · intro falseBits word hw
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
    by_cases adj : tail j k = true
    · simpa [adj] using falseBits k adj
    · simp [adj]

theorem availableBits_bit {t h : ℕ} (tail : AdjMatrix t) (current : List ℕ) (j : Fin t)
    (i : Fin h) : (availableBits h tail current j).testBit i.val = true ↔
      ∀ k : Fin t, tail j k = true → (listProfile current k.val).testBit i.val = false := by
  simp [availableBits, testBit_encodeMask, i.isLt, occupiedBits_bit_false]

def compatibleProfiles {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (profiles : Fin t → ℕ) : Prop :=
  ∀ u v, tail u v = true → ∀ i : Fin h,
    (profiles u).testBit i.val = true → (profiles v).testBit i.val = false

theorem profile_bits_available {t h : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (compat : compatibleProfiles h tail profiles) (k : ℕ) (j : Fin t) (i : Fin h)
    (on : (profiles j).testBit i.val = true) :
    (availableBits h tail ((List.ofFn profiles).take k) j).testBit i.val = true := by
  apply (availableBits_bit tail _ j i).mpr
  intro l adj
  by_cases was : l.val < k
  · rw [listProfile_take_of_lt profiles l was]
    exact compat j l adj i on
  · rw [listProfile_take_of_le profiles l (Nat.le_of_not_gt was)]
    exact Nat.zero_testBit _

/-- List the masks on `width` bits using only bits of `allowed`. -/
def submasks : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | width + 1, allowed =>
    let tails := submasks width (allowed >>> 1)
    let zeros := tails.map (Nat.bit false)
    if allowed.testBit 0 then zeros ++ tails.map (Nat.bit true) else zeros

private theorem bit_rebuild (word : ℕ) : Nat.bit (word.testBit 0) (word >>> 1) = word := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => rw [Nat.testBit_bit_zero]
  | succ i => rw [Nat.testBit_bit_succ, Nat.testBit_shiftRight, Nat.add_comm]

theorem mem_submasks_of_bits {width allowed word : ℕ} (bound : word < 2^width)
    (bits : ∀ i < width, word.testBit i = true → allowed.testBit i = true) :
    word ∈ submasks width allowed := by
  induction width generalizing word allowed with
  | zero =>
    have hw : word = 0 := by simp at bound; omega
    simp [submasks, hw]
  | succ width ih =>
    have shift_lt : word >>> 1 < 2^width := by
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using bound)
    have shift_bits (i : ℕ) (hi : i < width) (hit : (word >>> 1).testBit i = true) :
        (allowed >>> 1).testBit i = true := by
      simp only [Nat.testBit_shiftRight] at hit ⊢
      exact bits _ (by omega) hit
    have htail := ih shift_lt shift_bits
    by_cases hbit : word.testBit 0 = true
    · have ha : allowed.testBit 0 = true := bits 0 (by omega) hbit
      simp only [submasks, ha, if_true, List.mem_append]
      refine Or.inr (List.mem_map.mpr ⟨word >>> 1, htail, ?_⟩)
      simpa [hbit] using bit_rebuild word
    · have hone : word.testBit 0 = false := Bool.eq_false_of_not_eq_true hbit
      have memZero : word ∈ (submasks width (allowed >>> 1)).map (Nat.bit false) := by
        refine List.mem_map.mpr ⟨word >>> 1, htail, ?_⟩
        simpa [hone] using bit_rebuild word
      cases hA : allowed.testBit 0
      · simpa only [submasks, hA, Bool.false_eq_true, if_false] using memZero
      · simp only [submasks, hA, if_true, List.mem_append]
        exact Or.inl memZero

def columnsOrderedBool (h : ℕ) (profiles : List ℕ) : Bool :=
  decide ((List.ofFn fun i : Fin h => columnCode profiles i.val).IsChain (· ≥ ·))

theorem columnsOrderedBool_of_ordered {h : ℕ} {profiles : List ℕ} (ha : columnsOrdered h profiles) :
    columnsOrderedBool h profiles = true := by
  unfold columnsOrderedBool
  apply decide_eq_true
  rw [List.isChain_ofFn]
  exact fun i hi => ha (by change i ≤ i + 1; omega)

def tailChoices {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (current : List ℕ) : List ℕ :=
  if next : current.length < t then
    (submasks h (availableBits h tail current ⟨current.length, next⟩)).filter fun word =>
      decide (degree tail ⟨current.length, next⟩ + maskWeight h word ≤ 9) &&
        columnsOrderedBool h (current ++ [word])
  else []

theorem profile_mem_tailChoices {t h : ℕ} {tail : AdjMatrix t} {profiles : Fin t → ℕ}
    (bound : ∀ i, profiles i < 2^h) (compat : compatibleProfiles h tail profiles)
    (ordered : columnsOrdered h (List.ofFn profiles))
    (degreeBound : ∀ i, degree tail i + maskWeight h (profiles i) ≤ 9) (j : Fin t) :
    profiles j ∈ tailChoices h tail ((List.ofFn profiles).take j.val) := by
  have hlen : ((List.ofFn profiles).take j.val).length = j.val := by
    simp [List.length_take]
  have hnext : ((List.ofFn profiles).take j.val).length < t := by rw [hlen]; exact j.isLt
  unfold tailChoices
  rw [dif_pos hnext, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  have same : (⟨((List.ofFn profiles).take j.val).length, hnext⟩ : Fin t) = j := Fin.ext hlen
  constructor
  · apply mem_submasks_of_bits (bound j)
    intro i hi on
    rw [same]
    exact profile_bits_available compat j.val j ⟨i, hi⟩ on
  · refine ⟨by simpa only [same] using degreeBound j, columnsOrderedBool_of_ordered ?_⟩
    have hj : j.val < (List.ofFn profiles).length := by simp
    have htake : (List.ofFn profiles).take (j.val + 1) =
        (List.ofFn profiles).take j.val ++ [profiles j] := by
      simp [List.take_succ_eq_append_getElem hj]
    exact htake ▸ columnsOrdered_take ordered (j.val + 1)

private theorem columnsOrderedBool_append {h : ℕ} {current : List ℕ} {word : ℕ} :
    columnsOrderedBool h (current ++ [word]) = true ↔
      columnsOrderedBool h current = true ∧
        ∀ i < h - 1, columnCode current i = columnCode current (i + 1) →
          (word.testBit (i + 1)).toNat ≤ (word.testBit i).toNat := by
  simp only [columnsOrderedBool, decide_eq_true_eq, List.isChain_ofFn]
  have localCode (i : ℕ) :
      columnCode (current ++ [word]) i =
        2 * columnCode current i + (word.testBit i).toNat := by
    rw [columnCode_append]
    change 2 ^ 1 * columnCode current i + (2 * 0 + (word.testBit i).toNat) = _
    simp
  constructor
  · intro chain
    constructor
    · intro i hi
      have q := chain i hi
      simp only [localCode] at q
      have a : (word.testBit i).toNat ≤ 1 := by cases word.testBit i <;> decide
      omega
    · intro i hi eq
      have q := chain i (by omega)
      simp only [localCode, eq] at q
      omega
  · rintro ⟨chain, tied⟩ i hi
    simp only [localCode]
    have q := chain i hi
    by_cases eq : columnCode current i = columnCode current (i + 1)
    · have := tied i (by omega) eq
      omega
    · have a : (word.testBit (i + 1)).toNat ≤ 1 := by cases word.testBit (i + 1) <;> decide
      omega

private def tiePositions (h : ℕ) (current : List ℕ) : List ℕ :=
  (List.range (h - 1)).filter (fun i => columnCode current i == columnCode current (i + 1))

private theorem tiePositions_restrict {h : ℕ} {current : List ℕ} {word : ℕ} :
    ((tiePositions h current).all fun i =>
      !word.testBit (i + 1) || word.testBit i) = true ↔
        ∀ i < h - 1, columnCode current i = columnCode current (i + 1) →
          (word.testBit (i + 1)).toNat ≤ (word.testBit i).toNat := by
  simp only [tiePositions, List.all_eq_true, List.mem_filter, List.mem_range, beq_iff_eq, and_imp]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => ?_
  cases word.testBit i <;> cases word.testBit (i + 1) <;> decide

/-- Choose the next row using cached degrees and currently tied columns. -/
def tailChoicesDegrees {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (base : Fin t → ℕ)
    (current : List ℕ) : List ℕ :=
  if next : current.length < t then
    if columnsOrderedBool h current then
      let j : Fin t := ⟨current.length, next⟩
      let tied := tiePositions h current
      let available := availableBits h tail current j
      (submasks h available).filter fun word =>
        decide (base j + maskWeightFast h word ≤ 9) &&
          tied.all (fun i => !word.testBit (i + 1) || word.testBit i)
    else []
  else []

theorem tailChoicesDegrees_eq {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (base : Fin t → ℕ)
    (cached : ∀ j, base j = degree tail j) (current : List ℕ) :
    tailChoicesDegrees h tail base current = tailChoices h tail current := by
  unfold tailChoicesDegrees tailChoices
  split
  next hn =>
    dsimp only
    by_cases ord : columnsOrderedBool h current = true
    · simp only [ord, if_true, cached, maskWeightFast_eq]
      congr 1
      funext word
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, columnsOrderedBool_append, ord, true_and, tiePositions_restrict]
    · simp only [ord, Bool.false_eq_true, if_false]
      rw [eq_comm, List.filter_eq_nil_iff]
      intro word _ hw
      simp only [Bool.and_eq_true] at hw
      exact ord ((columnsOrderedBool_append.mp hw.2).1)
  next hn => rfl

/-- Choose the next row by testing the new bits only in currently tied columns. -/
def tailChoicesList {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (current : List ℕ) : List ℕ :=
  tailChoicesDegrees h tail (fun j => ((List.finRange t).map fun k => (tail j k).toNat).sum) current

theorem tailChoicesList_eq {t : ℕ} (h : ℕ) (tail : AdjMatrix t) (current : List ℕ) :
    tailChoicesList h tail current = tailChoices h tail current := by
  apply tailChoicesDegrees_eq
  intro j
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  unfold degree
  apply sum_congr rfl
  intro k _
  cases tail j k <;> rfl

end Erdos23Enumeration.IndependentCoreLayout
