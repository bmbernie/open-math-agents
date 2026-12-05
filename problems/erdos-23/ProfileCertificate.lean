import DenseEnumeration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bits

/-!
Exact linear certificates for extending cuts across the independent neighborhood of a vertex.
The distinguished vertex is placed on side zero. Each profile records the other neighbors
of a vertex of the independent set.
-/

namespace Erdos23Profile

open Finset
open scoped BigOperators

inductive Row (t : ℕ) where
  | edgeLower
  | edgeUpper
  | degree (i : Fin t)
  | cut (colors : ℕ)
  deriving DecidableEq

def ones (t mask : ℕ) : ℕ :=
  ((List.range t).filter (fun i => mask.testBit i)).length

theorem ones_eq_sum (t mask : ℕ) :
    ones t mask = ∑ i : Fin t, if mask.testBit i.val then 1 else 0 := by
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    rw [ones, List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    change ones t mask + _ = _
    rw [ih]
    cases h : mask.testBit t <;> simp [h]

def addedLoss (t colors mask : ℕ) : ℕ :=
  min (1 + ones t (mask &&& ((2 ^ t - 1) ^^^ colors))) (ones t (mask &&& colors))

theorem addedLoss_eq_sum (t colors mask : ℕ) :
    addedLoss t colors mask =
      min (1 + ∑ i : Fin t, if mask.testBit i.val && !(colors.testBit i.val) then 1 else 0)
        (∑ i : Fin t, if mask.testBit i.val && colors.testBit i.val then 1 else 0) := by
  simp only [addedLoss, ones_eq_sum, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Fin.isLt, decide_true, Bool.true_xor]

def coefficient {t : ℕ} (row : Row t) (mask : ℕ) : ℤ :=
  match row with
  | .edgeLower => -(ones t mask : ℤ)
  | .edgeUpper => ones t mask
  | .degree i => Int.ofNat (if mask.testBit i.val then 1 else 0)
  | .cut colors => -(addedLoss t colors mask : ℤ)

def bound {t : ℕ} (lo hi d beta edges : ℕ) (degree : Fin t → ℕ)
    (loss : ℕ → ℕ) (row : Row t) : ℤ :=
  match row with
  | .edgeLower => (edges : ℤ) + d - lo
  | .edgeUpper => (hi : ℤ) - edges - d
  | .degree i => (d : ℤ) - degree i
  | .cut colors => (loss colors : ℤ) - beta

def combined {t : ℕ} (certificate : List (Row t × ℕ))
    (f : Row t → ℤ) : ℤ :=
  (certificate.map (fun (row, weight) => (weight : ℤ) * f row)).sum

private theorem sum_coefficient_le {α : Type*} {t lo hi d beta edges m : ℕ}
    {S : Finset α} {profile : α → ℕ} {degree : Fin t → ℕ} {loss : ℕ → ℕ}
    (hlo : lo ≤ m) (hhi : m ≤ hi)
    (he : m = edges + d + ∑ x ∈ S, ones t (profile x))
    (hd : ∀ i : Fin t, degree i + ∑ x ∈ S, (if (profile x).testBit i.val then 1 else 0) ≤ d)
    (hc : ∀ colors, beta ≤ loss colors + ∑ x ∈ S, addedLoss t colors (profile x))
    (row : Row t) :
    (∑ x ∈ S, coefficient row (profile x)) ≤ bound lo hi d beta edges degree loss row := by
  cases row with
  | edgeLower =>
    simp only [coefficient, bound, sum_neg_distrib, ← Nat.cast_sum]
    omega
  | edgeUpper =>
    simp only [coefficient, bound, ← Nat.cast_sum]
    omega
  | degree i =>
    have h := hd i
    change (∑ x ∈ S, ((if (profile x).testBit i.val then 1 else 0 : ℕ) : ℤ)) ≤
      (d : ℤ) - (degree i : ℤ)
    rw [← Nat.cast_sum (R := ℤ) S (fun x => if (profile x).testBit i.val then 1 else 0)]
    omega
  | cut colors =>
    have h := hc colors
    simp only [coefficient, bound, sum_neg_distrib, ← Nat.cast_sum]
    omega

private theorem sum_combined_le {α : Type*} {t : ℕ} (S : Finset α)
    (profile : α → ℕ) (b : Row t → ℤ) (rows : List (Row t × ℕ))
    (h : ∀ row, (∑ x ∈ S, coefficient row (profile x)) ≤ b row) :
    (∑ x ∈ S, combined rows (fun row => coefficient row (profile x))) ≤ combined rows b := by
  induction rows with
  | nil => simp [combined]
  | cons entry rest ih =>
    obtain ⟨row, weight⟩ := entry
    simp only [combined, List.map_cons, List.sum_cons] at ih ⊢
    rw [sum_add_distrib, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (h row) (Int.natCast_nonneg weight)) ih

/-- A nonnegative linear combination may certify that every such family of profiles is impossible. -/
theorem profiles_impossible {α : Type*} {t lo hi d beta edges m : ℕ}
    {S : Finset α} {profile : α → ℕ} {degree : Fin t → ℕ} {loss : ℕ → ℕ}
    (rows : List (Row t × ℕ)) (lower : ℤ)
    (hcard : S.card = d) (hlo : lo ≤ m) (hhi : m ≤ hi)
    (he : m = edges + d + ∑ x ∈ S, ones t (profile x))
    (hd : ∀ i : Fin t, degree i + ∑ x ∈ S, (if (profile x).testBit i.val then 1 else 0) ≤ d)
    (hc : ∀ colors, beta ≤ loss colors + ∑ x ∈ S, addedLoss t colors (profile x))
    (hlower : ∀ x ∈ S, lower ≤ combined rows (fun row => coefficient row (profile x)))
    (hstrict : combined rows (bound lo hi d beta edges degree loss) < (d : ℤ) * lower) : False := by
  have hu := sum_combined_le S profile _ rows (sum_coefficient_le hlo hhi he hd hc)
  have hl := sum_le_sum (f := fun _ : α => lower) (s := S) hlower
  simp only [sum_const, nsmul_eq_mul, hcard] at hl
  omega

def independentMask (t word mask : ℕ) : Prop :=
  ∀ i j : Fin t, mask.testBit i.val = true → mask.testBit j.val = true →
    Erdos23Enumeration.adj word i.val j.val = false

def maskLoss (t word colors : ℕ) : ℕ :=
  Erdos23Enumeration.orderedEdges (fun i j : Fin t =>
    Erdos23Enumeration.adj word i.val j.val && (colors.testBit i.val == colors.testBit j.val)) / 2

def maskEdges (t word : ℕ) : ℕ :=
  Erdos23Enumeration.orderedEdges (Erdos23Enumeration.matrix t word) / 2

def verifies {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ)) (lower : ℤ) : Prop :=
  (∀ mask : Fin (2 ^ t), independentMask t word mask.val →
    lower ≤ combined rows (fun row => coefficient row mask.val)) ∧
  combined rows
      (bound lo hi d beta (maskEdges t word)
        (Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word)) (maskLoss t word)) <
    (d : ℤ) * lower

theorem checked_profiles_impossible {α : Type*} {t lo hi d beta word m : ℕ}
    {S : Finset α} {profile : α → ℕ} (rows : List (Row t × ℕ)) (lower : ℤ)
    (hcert : verifies lo hi d beta word rows lower)
    (hcard : S.card = d) (hlo : lo ≤ m) (hhi : m ≤ hi)
    (he : m = maskEdges t word + d + ∑ x ∈ S, ones t (profile x))
    (hd : ∀ i : Fin t,
      Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word) i +
        ∑ x ∈ S, (if (profile x).testBit i.val then 1 else 0) ≤ d)
    (hc : ∀ colors, beta ≤ maskLoss t word colors + ∑ x ∈ S, addedLoss t colors (profile x))
    (hind : ∀ x ∈ S, profile x < 2 ^ t ∧ independentMask t word (profile x)) : False := by
  apply profiles_impossible rows lower hcard hlo hhi he hd hc _ hcert.2
  intro x hx
  obtain ⟨hb, hI⟩ := hind x hx
  exact hcert.1 ⟨profile x, hb⟩ hI

instance (t word mask : ℕ) : Decidable (independentMask t word mask) :=
  inferInstanceAs (Decidable (∀ i j : Fin t,
    mask.testBit i.val = true → mask.testBit j.val = true →
    Erdos23Enumeration.adj word i.val j.val = false))

instance {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ)) (lower : ℤ) :
    Decidable (verifies lo hi d beta word rows lower) := by
  unfold verifies
  infer_instance

private def sumBoolRow (t : ℕ) (f : ℕ → Bool) : ℕ := ((List.range t).filter f).length

private theorem sumBoolRow_eq (t : ℕ) (f : ℕ → Bool) :
    sumBoolRow t f = ∑ i : Fin t, if f i.val then 1 else 0 := by
  induction t with
  | zero => simp [sumBoolRow]
  | succ t ih =>
    rw [sumBoolRow, List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    change sumBoolRow t f + _ = _
    rw [ih]
    cases h : f t <;> simp [h]

private def sumBoolEdges (t : ℕ) (f : ℕ → ℕ → Bool) : ℕ :=
  ((List.range t).map (fun i => sumBoolRow t (f i))).sum / 2

private theorem sumBoolEdges_eq (t : ℕ) (f : ℕ → ℕ → Bool) :
    sumBoolEdges t f = Erdos23Enumeration.orderedEdges (fun i j : Fin t => f i.val j.val) / 2 := by
  have sumRange (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ i : Fin n, g i.val := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]; simp
  simp [sumBoolEdges, sumRange, sumBoolRow_eq, Erdos23Enumeration.orderedEdges,
    Erdos23Enumeration.degree]

def verifiesWith {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ))
    (lower : ℤ) (profiles : List ℕ) (coeff : Row t → ℕ → ℤ) : Bool :=
  let edge := Erdos23Enumeration.adj word
  decide (combined rows
      (bound lo hi d beta (sumBoolEdges t edge) (fun i => sumBoolRow t (edge i.val))
        (fun colors => sumBoolEdges t (fun i j => edge i j && (colors.testBit i == colors.testBit j)))) <
    (d : ℤ) * lower) &&
  profiles.all (fun mask => decide (lower ≤ combined rows (fun row => coeff row mask)))

theorem verifies_of_verifiesWith {t lo hi d beta word : ℕ} {rows : List (Row t × ℕ)} {lower : ℤ}
    {profiles : List ℕ} {coeff : Row t → ℕ → ℤ}
    (hProfiles : profiles = Erdos23Enumeration.independentProfiles word t)
    (hCoeff : ∀ row mask, coeff row mask = coefficient row mask)
    (h : verifiesWith lo hi d beta word rows lower profiles coeff = true) :
    verifies lo hi d beta word rows lower := by
  simp only [verifiesWith, hProfiles, hCoeff, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · intro mask hI
    have hm := List.all_eq_true.1 h.2 mask.val
      (Erdos23Enumeration.mem_independentProfiles mask.isLt hI)
    exact of_decide_eq_true hm
  · have hEdges : sumBoolEdges t (Erdos23Enumeration.adj word) = maskEdges t word :=
      sumBoolEdges_eq _ _
    have hDegree : (fun i : Fin t => sumBoolRow t (Erdos23Enumeration.adj word i.val)) =
        Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word) :=
      funext fun i => sumBoolRow_eq _ _
    have hLoss : (fun colors => sumBoolEdges t (fun i j =>
        Erdos23Enumeration.adj word i j && (colors.testBit i == colors.testBit j))) =
        maskLoss t word := funext fun _ => sumBoolEdges_eq _ _
    rw [hEdges, hDegree, hLoss] at h
    exact h.1

def verifiesBool {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Row t × ℕ))
    (lower : ℤ) : Bool :=
  verifiesWith lo hi d beta word rows lower (Erdos23Enumeration.independentProfiles word t) coefficient

theorem verifies_of_bool {t lo hi d beta word : ℕ} {rows : List (Row t × ℕ)} {lower : ℤ}
    (h : verifiesBool lo hi d beta word rows lower = true) : verifies lo hi d beta word rows lower :=
  verifies_of_verifiesWith rfl (fun _ _ => rfl) h

/-- Decode one short integral cut certificate for a residual graph. -/
def unpackCutCertificate (t word : ℕ) : ℤ × List (Row t × ℕ) :=
  let lower := -Int.ofNat ((word >>> 3) % 32)
  let rows := (List.range (word % 8)).map fun i =>
    let entry := (word >>> (8 + 24 * i)) % 2 ^ 24
    let code := entry % 2 ^ 16
    let row := if code = 0 then Row.edgeLower else if code = 1 then Row.edgeUpper else
      if hi : code - 2 < t then Row.degree ⟨code - 2, hi⟩ else Row.cut (code - 2 - t)
    (row, entry >>> 16)
  (lower, rows)

end Erdos23Profile
