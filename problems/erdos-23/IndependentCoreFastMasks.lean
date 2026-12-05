import IndependentCoreMask
import FastDegreeTwelveCertificate

/-! Packed profile checks for thirteen-vertex complementary cores. -/

namespace N5Reduction.IndependentCoreMask

open Finset Erdos23Enumeration

def countThirteen (mask : ℕ) : ℕ := Erdos23Profile.countTwelve mask + if mask.testBit 12 then 1 else 0

theorem countThirteen_eq (mask : ℕ) : countThirteen mask = Erdos23Profile.ones 13 mask := by
  have last : Erdos23Profile.ones 13 mask = Erdos23Profile.ones 12 mask +
      (if mask.testBit 12 then 1 else 0) := by
    change Erdos23Profile.ones (12 + 1) mask = _
    rw [Erdos23Profile.ones, List.range_succ, List.filter_append, List.length_append]
    cases h : mask.testBit 12 <;> simp [Erdos23Profile.ones, h]
  rw [last, countThirteen, Erdos23Profile.countTwelve_eq]

def Row.coefficientThirteen (row : Row 13) (mask : ℕ) : ℤ :=
  match row with
  | .cut colors => min (countThirteen (mask &&& colors))
      (countThirteen (mask &&& (8191 ^^^ colors)))
  | .degreeUpper v => -(if mask.testBit v.val then 1 else 0)
  | .edgesLower => countThirteen mask

theorem Row.coefficientThirteen_eq (row : Row 13) (mask : ℕ) :
    row.coefficientThirteen mask = row.coefficient mask := by
  cases row <;> simp only [Row.coefficientThirteen, Row.coefficient, countThirteen_eq] <;> rfl

def verifiesThirteen (lo cap minDegree count word : ℕ) (rows : List (Term 13)) : Bool :=
  rows.all (fun term => term.offset == term.row.offset lo cap word) &&
    (Erdos23Catalogue.FastResidual.independentProfiles word 13).all (fun mask =>
      let size := countThirteen mask
      if minDegree ≤ size ∧ size ≤ cap then
        decide ((rows.map fun term => (term.weight : ℤ) *
          ((count : ℤ) * term.row.coefficientThirteen mask + term.offset)).sum < 0)
      else true)

theorem verifiesThirteen_eq (lo cap minDegree count word : ℕ) (rows : List (Term 13)) :
    verifiesThirteen lo cap minDegree count word rows = verifies lo cap minDegree count word rows := by
  simp only [verifiesThirteen, verifies, Erdos23Catalogue.FastResidual.independentProfiles_eq,
    countThirteen_eq, Row.coefficientThirteen_eq, score]
  rfl

end N5Reduction.IndependentCoreMask
