import PreparedGramRows
import Mathlib.Algebra.Order.Ring.Abs

/-! Validate Gram rows by packing their bounded integer coefficients in a radix. -/
namespace Erdos23Enumeration

open Erdos23RegularEight

private def pack (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + base * pack base xs

/-- Coefficient zero is the least significant digit. -/
def packRow {n : ℕ} (base : ℤ) (coeff : Fin n → ℤ) : ℤ :=
  pack base (List.ofFn coeff)

private theorem packRow_succ (base : ℤ) (f : Fin (n + 1) → ℤ) :
    packRow base f = f 0 + base * packRow base (fun i => f i.succ) := by
  rw [packRow, List.ofFn_succ]
  rfl

private theorem packRow_eq_of_bounded {base limit : ℤ} (baseLarge : 2 * limit < base)
    (nonneg : 0 ≤ limit) {n : ℕ} {f g : Fin n → ℤ}
    (hf : ∀ i, |f i| ≤ limit) (hg : ∀ i, |g i| ≤ limit)
    (eq : packRow base f = packRow base g) : f = g := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [packRow_succ, packRow_succ] at eq
    have fbound := abs_le.mp (hf 0)
    have gbound := abs_le.mp (hg 0)
    have digits := congrArg (fun x => (x + limit) % base) eq
    rw [add_right_comm (f 0), add_right_comm (g 0), Int.add_mul_emod_self_left,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega : 0 ≤ f 0 + limit) (by omega),
      Int.emod_eq_of_lt (by omega : 0 ≤ g 0 + limit) (by omega)] at digits
    have first : f 0 = g 0 := by omega
    rw [first, add_right_inj] at eq
    have tail := mul_left_cancel₀ (show base ≠ 0 by omega) eq
    have rest := ih (fun i => hf i.succ) (fun i => hg i.succ) tail
    exact funext (Fin.cases first (congrFun rest))

private theorem packRow_zero (base : ℤ) (n : ℕ) :
    packRow base (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packRow_succ, ih, mul_zero, zero_add]

private theorem packRow_add_smul (base a : ℤ) (f g : Fin n → ℤ) :
    packRow base (fun i => a * f i + g i) = a * packRow base f + packRow base g := by
  induction n with
  | zero => simp [packRow, pack]
  | succ n ih =>
    rw [packRow_succ, packRow_succ base f, packRow_succ base g, ih]
    ring

/-- The checked dot products are linear combinations of the packed input vectors. -/
def packedGramRow (base : ℤ) (n : ℕ) (vectors : DenseMomentVectors) (i : ℕ) : ℤ :=
  (vectors.map fun (w, a) =>
    (w : ℤ) * (a[i]?.getD 0) * packRow base (fun j : Fin n => a[j.val]?.getD 0)).sum

/-- Reuse the packed vectors when checking several rows of the same matrix. -/
def packedGramRowCached (vectors : DenseMomentVectors) (packed : List ℤ) (i : ℕ) : ℤ :=
  ((vectors.zip packed).map fun ((w, a), digits) => (w : ℤ) * (a[i]?.getD 0) * digits).sum

theorem packedGramRow_eq_cached (base : ℤ) (n : ℕ) (vectors : DenseMomentVectors)
    (packed : List ℤ) (i : ℕ)
    (checked : packed = vectors.map fun (_, a) => packRow base (fun j : Fin n => a[j.val]?.getD 0)) :
    packedGramRow base n vectors i = packedGramRowCached vectors packed i := by
  subst packed
  induction vectors with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨w, a⟩
    simp only [packedGramRow, packedGramRowCached, List.map_cons, List.zip_cons_cons, List.sum_cons]
    exact congrArg (_ + ·) ih

def gramVectorBounds (n : ℕ) (maxAbs : ℤ) (vectors : DenseMomentVectors) : Bool :=
  vectors.all fun (_, a) => (List.range n).all fun j => decide (|a[j]?.getD 0| ≤ maxAbs)

theorem gramVectorBounds_append (n : ℕ) (maxAbs : ℤ) (u v : DenseMomentVectors) :
    gramVectorBounds n maxAbs (u ++ v) =
      (gramVectorBounds n maxAbs u && gramVectorBounds n maxAbs v) := by
  simp only [gramVectorBounds, List.all_append]

theorem gramVectorBounds_spec (n : ℕ) (maxAbs : ℤ) (vectors : DenseMomentVectors)
    (checked : gramVectorBounds n maxAbs vectors = true) :
    ∀ row ∈ vectors, ∀ j : Fin n, |row.2[j.val]?.getD 0| ≤ maxAbs := by
  intro row member j
  have bounds := List.all_eq_true.mp checked row member
  exact of_decide_eq_true (List.all_eq_true.mp bounds j.val (List.mem_range.mpr j.isLt))

private theorem packedGramRow_eq (base : ℤ) (n : ℕ) (vectors : DenseMomentVectors) (i : ℕ) :
    packRow base (fun j : Fin n => vectorCoefficient vectors i j.val) =
      packedGramRow base n vectors i := by
  induction vectors with
  | nil => exact packRow_zero base n
  | cons row rest ih =>
    rcases row with ⟨weight, values⟩
    change packRow base (fun j : Fin n =>
      (weight : ℤ) * (values[i]?.getD 0) * (values[j.val]?.getD 0) +
        vectorCoefficient rest i j.val) =
      (weight : ℤ) * (values[i]?.getD 0) * packRow base (fun j : Fin n => values[j.val]?.getD 0) +
        packedGramRow base n rest i
    rw [packRow_add_smul, ih]

private theorem vectorCoefficient_abs_le (vectors : DenseMomentVectors) (maxAbs : ℤ)
    (hMax : 0 ≤ maxAbs) (i j : Fin n)
    (bounded : ∀ row ∈ vectors, ∀ k : Fin n, |row.2[k.val]?.getD 0| ≤ maxAbs) :
    |vectorCoefficient vectors i.val j.val| ≤
      ((vectors.map fun row => (row.1 : ℤ)).sum) * (maxAbs * maxAbs) := by
  induction vectors with
  | nil => simp [vectorCoefficient]
  | cons row rest ih =>
    rcases row with ⟨w, a⟩
    have left := bounded (w, a) (by simp) i
    have right := bounded (w, a) (by simp) j
    have tail := ih (fun row hr => bounded row (List.mem_cons_of_mem _ hr))
    calc
      _ ≤ |(w : ℤ) * (a[i.val]?.getD 0) * (a[j.val]?.getD 0)| +
          |vectorCoefficient rest i.val j.val| := abs_add_le ..
      _ ≤ (w : ℤ) * (maxAbs * maxAbs) + _ := by
        apply add_le_add _ tail
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg w), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul left right (abs_nonneg _) hMax) (Int.natCast_nonneg w)
      _ = _ := by simp [add_mul]

/-- A packed identity checks every coefficient in a table row. -/
theorem preparedGramRowOK_of_packed (T : SparseMomentTable) (vectors : DenseMomentVectors)
    (base maxAbs : ℤ) (hMax : 0 ≤ maxAbs)
    (within : ∀ row ∈ vectors, ∀ j : Fin T.codes.length, |row.2[j.val]?.getD 0| ≤ maxAbs)
    (i : Fin T.codes.length)
    (limit : ℤ) (limitNonneg : 0 ≤ limit)
    (baseLarge : 2 * limit < base)
    (coeffBound : (vectors.map fun row => (row.1 : ℤ)).sum * (maxAbs * maxAbs) ≤ limit)
    (rowBound : ∀ j : Fin T.codes.length, |(T.values[i.val]?.getD #[])[j.val]?.getD 0| ≤ limit)
    (identity : packRow base (fun j : Fin T.codes.length =>
      (T.values[i.val]?.getD #[])[j.val]?.getD 0) = packedGramRow base T.codes.length vectors i.val) :
    preparedGramRowOK T vectors i.val = true := by
  rw [← packedGramRow_eq] at identity
  have agreement := packRow_eq_of_bounded baseLarge limitNonneg rowBound
    (fun j => (vectorCoefficient_abs_le vectors maxAbs hMax i j within).trans coeffBound) identity
  apply List.all_eq_true.mpr
  intro j hj
  exact decide_eq_true (congrFun agreement ⟨j, List.mem_range.mp hj⟩)

end Erdos23Enumeration
