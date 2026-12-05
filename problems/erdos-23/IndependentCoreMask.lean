import ProfileCertificate

/-! Executable integer certificates for the possible profiles of a fixed core. -/

namespace N5Reduction.IndependentCoreMask

open Finset Erdos23Enumeration

inductive Row (b : ℕ) where
  | cut (colors : ℕ)
  | degreeUpper (vertex : Fin b)
  | edgesLower

structure Term (b : ℕ) where
  weight : ℕ
  row : Row b
  offset : ℤ

def Row.coefficient {b : ℕ} (row : Row b) (mask : ℕ) : ℤ :=
  match row with
  | .cut colors => min (Erdos23Profile.ones b (mask &&& colors))
      (Erdos23Profile.ones b (mask &&& ((2 ^ b - 1) ^^^ colors)))
  | .degreeUpper v => -(if mask.testBit v.val then 1 else 0)
  | .edgesLower => Erdos23Profile.ones b mask

def Row.offset {b : ℕ} (lo cap word : ℕ) (row : Row b) : ℤ :=
  match row with
  | .cut colors => (Erdos23Profile.maskLoss b word colors : ℤ) - 26
  | .degreeUpper v => (cap : ℤ) - (degree (matrix b word) v : ℤ)
  | .edgesLower => (Erdos23Profile.maskEdges b word : ℤ) - lo

def score {b : ℕ} (count : ℕ) (rows : List (Term b)) (mask : ℕ) : ℤ :=
  (rows.map fun term => (term.weight : ℤ) * ((count : ℤ) * term.row.coefficient mask + term.offset)).sum

def verifies {b : ℕ} (lo cap minDegree count word : ℕ) (rows : List (Term b)) : Bool :=
  rows.all (fun term => term.offset == term.row.offset lo cap word) &&
    (independentProfiles word b).all (fun mask =>
      let size := Erdos23Profile.ones b mask
      if minDegree ≤ size ∧ size ≤ cap then decide (score count rows mask < 0) else true)

theorem offsets_verified {b lo cap minDegree count word : ℕ} {rows : List (Term b)}
    (verified : verifies lo cap minDegree count word rows = true) {term : Term b} (ht : term ∈ rows) :
    term.offset = term.row.offset lo cap word := by
  simp only [verifies, Bool.and_eq_true] at verified
  simpa using List.all_eq_true.1 verified.1 term ht

theorem score_negative {b lo cap minDegree count word mask : ℕ} {rows : List (Term b)}
    (verified : verifies lo cap minDegree count word rows = true) (fit : mask < 2 ^ b)
    (independent : Erdos23Profile.independentMask b word mask) (hmin : minDegree ≤ Erdos23Profile.ones b mask)
    (hmax : Erdos23Profile.ones b mask ≤ cap) : score count rows mask < 0 := by
  simp only [verifies, Bool.and_eq_true] at verified
  have hm := List.all_eq_true.1 verified.2 mask (mem_independentProfiles fit independent)
  have hs : minDegree ≤ Erdos23Profile.ones b mask ∧ Erdos23Profile.ones b mask ≤ cap := ⟨hmin, hmax⟩
  simpa only [if_pos hs, decide_eq_true_eq] using hm

end N5Reduction.IndependentCoreMask
