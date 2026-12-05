import FlagReplayPackedCoefficient
import FlagReplayCore
import PackedGramRows
import Mathlib.Tactic.Ring

/-! Interpret a packed row as an exact Gram coefficient reader. -/

namespace Erdos23Enumeration

open Erdos23RegularEight

private theorem packing_step (B : ℤ) (f : Fin (n+1) → ℤ) :
    packRow B f = f 0 + B * packRow B (fun i => f i.succ) := by
  rw [packRow, List.ofFn_succ]
  rfl

private theorem packing_linear (B c : ℤ) (f g : Fin n → ℤ) :
    packRow B (fun i => c * f i + g i) = c * packRow B f + packRow B g := by
  induction n with
  | zero => change (0 : ℤ) = c * 0 + 0; simp
  | succ n ih =>
    rw [packing_step, packing_step B f, packing_step B g, ih]
    ring

private theorem packing_zero (B : ℤ) (n : ℕ) :
    packRow B (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packing_step, ih, mul_zero, add_zero]

private theorem source_pack (B : ℤ) (vs : DenseMomentVectors) (i n : ℕ) :
    packRow B (fun j : Fin n => vectorCoefficient vs i j.val) = packedGramRow B n vs i := by
  induction vs with
  | nil => exact packing_zero B n
  | cons row tail ih =>
    rcases row with ⟨w, vec⟩
    change packRow B (fun j : Fin n =>
      (w : ℤ) * (vec[i]?.getD 0) * (vec[j.val]?.getD 0) +
        vectorCoefficient tail i j.val) =
        (w : ℤ) * (vec[i]?.getD 0) * packRow B (fun j : Fin n => vec[j.val]?.getD 0) +
        packedGramRow B n tail i
    rw [packing_linear, ih]

private theorem source_bound (vs : DenseMomentVectors) (m : ℤ) (hm : 0 ≤ m) (i j : Fin n)
    (within : ∀ v ∈ vs, ∀ x : Fin n, |v.2[x.val]?.getD 0| ≤ m) :
    |vectorCoefficient vs i.val j.val| ≤ ((vs.map fun row => (row.1 : ℤ)).sum) * (m*m) := by
  induction vs with
  | nil => simp [vectorCoefficient]
  | cons a rest ih =>
    obtain ⟨w,v⟩ := a
    have hb₁ := within (w,v) (by simp) i
    have hb₂ := within (w,v) (by simp) j
    have tail := ih (fun row hr => within row (List.mem_cons_of_mem _ hr))
    calc
      _ ≤ |(w : ℤ) * (v[i.val]?.getD 0) * (v[j.val]?.getD 0)| +
          |vectorCoefficient rest i.val j.val| := abs_add_le ..
      _ ≤ (w : ℤ) * (m*m) + _ := by
        apply add_le_add _ tail
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg w), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hb₁ hb₂ (abs_nonneg _) hm) (Int.natCast_nonneg w)
      _ = _ := by simp [add_mul]

private theorem extract_digit {B : ℤ} (pos : 0 < B) (f : Fin n → ℤ)
    (within : ∀ a, 0 ≤ f a ∧ f a < B) (i : Fin n) :
    (packRow B f / B^i.val) % B = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pow_zero, Int.ediv_one, packing_step,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (within 0).1 (within 0).2]
    · have step : packRow B f / B =
          packRow B (fun x => f x.succ) := by
        rw [packing_step, Int.add_mul_ediv_left _ _ (ne_of_gt pos),
          Int.ediv_eq_zero_of_lt (within 0).1 (within 0).2, zero_add]
      simp only [Fin.val_succ, pow_succ', ← Int.ediv_ediv_of_nonneg (le_of_lt pos), step]
      exact ih (fun x => f x.succ) (fun a => within a.succ) j

private theorem vectorCoefficient_outside (vs : DenseMomentVectors) (i j : ℕ)
    (sizes : ∀ v ∈ vs, v.2.size = n) (outside : n ≤ i ∨ n ≤ j) :
    vectorCoefficient vs i j = 0 := by
  unfold vectorCoefficient
  have zeroEntries : ∀ v ∈ vs,
      (v.1 : ℤ) * (v.2[i]?.getD 0) * (v.2[j]?.getD 0) = 0 := by
    intro v mem
    rcases outside with hi | hj
    · have h : v.2.size ≤ i := sizes v mem ▸ hi
      rw [show v.2[i]? = none from Array.getElem?_eq_none_iff.2 h]
      simp
    · have h : v.2.size ≤ j := sizes v mem ▸ hj
      rw [show v.2[j]? = none from Array.getElem?_eq_none_iff.2 h]
      simp
  rw [List.map_congr_left zeroEntries]
  simp

theorem signedPackedCoefficient_eq (d size width : ℕ) (offs : ℤ) (packed : Array ℤ)
    (ranks : Array ℕ) (vectors : DenseMomentVectors)
    (maxAbs : ℤ) (bound : 0 ≤ maxAbs)
    (within : ∀ v ∈ vectors, ∀ j : Fin size, |v.2[j.val]?.getD 0| ≤ maxAbs)
    (sizes : ∀ v ∈ vectors, v.2.size = size)
    (coeffBound : ((vectors.map fun row => (row.1 : ℤ)).sum) * (maxAbs*maxAbs) ≤ offs)
    (radix : 2*offs < (2 : ℤ)^width)
    (rows : ∀ i : Fin size, packed[i.val]?.getD 0 =
      packedGramRow ((2 : ℤ)^width) size vectors i.val +
      packRow ((2 : ℤ)^width) (fun _ : Fin size => offs)) :
    Erd23Core.signedPackedCoefficient d size width offs packed ranks =
      Erd23Core.denseCoefficient d size vectors ranks := by
  funext a b
  let i := ranks[a%d]?.getD size
  let j := ranks[b%d]?.getD size
  let B : ℤ := (2 : ℤ)^width
  change (if i < size && j < size then (((packed[i]?.getD 0) >>> (width*j)) % B) - offs
    else 0) = vectorCoefficient vectors i j
  by_cases hi : i < size
  · by_cases hj : j < size
    · simp only [hi, hj, decide_true, Bool.true_and, ↓reduceIte]
      have key := rows ⟨i,hi⟩
      change packed[i]?.getD 0 = packedGramRow B size vectors i +
        packRow B (fun _ : Fin size => offs) at key
      have radPow : (2 : ℤ) ^ (width*j) = B^j := pow_mul .. 
      rw [key, Int.shiftRight_eq_div_pow, Int.natCast_pow, show ((2 : ℕ) : ℤ) = 2 from rfl, radPow, ← source_pack]
      have pieces : packRow B (fun j : Fin size => vectorCoefficient vectors i j.val + offs) =
          packRow B (fun j : Fin size => vectorCoefficient vectors i j.val) +
          packRow B (fun _ : Fin size => offs) := by
        convert packing_linear B 1 (fun j : Fin size => vectorCoefficient vectors i j.val)
          (fun _ => offs) using 1 <;> simp
      rw [← pieces]
      have good (a : Fin size) : 0 ≤ vectorCoefficient vectors i a.val + offs ∧
          vectorCoefficient vectors i a.val + offs < B := by
        have h := abs_le.mp ((source_bound vectors maxAbs bound ⟨i, hi⟩ a within).trans coeffBound)
        change -offs ≤ vectorCoefficient vectors i a.val ∧ vectorCoefficient vectors i a.val ≤ offs at h
        exact ⟨by omega, by change 2*offs < B at radix; omega⟩
      have pos : 0 < B := pow_pos (by decide) _
      have digit := extract_digit pos (fun x : Fin size => vectorCoefficient vectors i x.val + offs) good
        ⟨j,hj⟩
      change _ = vectorCoefficient vectors i j + offs at digit
      rw [digit, add_sub_cancel_right]
    · simp only [hi, hj, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact (vectorCoefficient_outside vectors i j sizes (Or.inr (Nat.le_of_not_gt hj))).symm
  · simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (vectorCoefficient_outside vectors i j sizes (Or.inl (Nat.le_of_not_gt hi))).symm

end Erdos23Enumeration



