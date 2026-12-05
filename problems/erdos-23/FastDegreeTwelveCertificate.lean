import FastResidualCertificates

/-! Evaluate twelve-bit profile counts and exact cut certificates. -/

namespace Erdos23Profile

open Finset Erdos23Enumeration

private theorem ones_succ (t mask : ℕ) :
    ones (t + 1) mask = ones t mask + (if mask.testBit t then 1 else 0) := by
  rw [ones, List.range_succ, List.filter_append, List.length_append]
  cases h : mask.testBit t <;> simp [ones, h]

private theorem ones_add (a b mask : ℕ) :
    ones (a + b) mask = ones a mask + ones b (mask >>> a) := by
  induction b with
  | zero => simp [ones]
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega, ones_succ, ones_succ, ih,
      Nat.testBit_shiftRight, Nat.add_assoc]

private def nibbleCount (mask : ℕ) : ℕ :=
  (0x4332322132212110 >>> (4 * (mask % 16))) % 16

private theorem nibbleCount_checked : ∀ i : Fin 16, nibbleCount i.val = ones 4 i.val := by
  decide +kernel

private theorem nibbleCount_eq (mask : ℕ) : nibbleCount mask = ones 4 mask := by
  have h := nibbleCount_checked ⟨mask % 16, Nat.mod_lt _ (by decide)⟩
  have hleft : nibbleCount (mask % 16) = nibbleCount mask := by simp [nibbleCount]
  have hright : ones 4 (mask % 16) = ones 4 mask := by
    simp only [ones_eq_sum]
    apply sum_congr rfl
    intro i _
    have hbit : (mask % 16).testBit i.val = mask.testBit i.val := by
      change (mask % (2 ^ 4)).testBit i.val = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [hbit]
  simpa only [hleft, hright] using h

def countTwelve (mask : ℕ) : ℕ :=
  nibbleCount mask + (nibbleCount (mask >>> 4) + nibbleCount ((mask >>> 4) >>> 4))

theorem countTwelve_eq (mask : ℕ) : countTwelve mask = ones 12 mask := by
  simp only [countTwelve, nibbleCount_eq]
  rw [show 12 = 4 + 8 by decide, ones_add, show 8 = 4 + 4 by decide, ones_add]

private def coefficientTwelve (row : Row 12) (mask : ℕ) : ℤ :=
  match row with
  | .edgeLower => -(countTwelve mask : ℤ)
  | .edgeUpper => countTwelve mask
  | .degree i => if mask.testBit i.val then 1 else 0
  | .cut colors => -(min (1 + countTwelve (mask &&& ((2 ^ 12 - 1) ^^^ colors)))
      (countTwelve (mask &&& colors)) : ℤ)

private theorem coefficientTwelve_eq (row : Row 12) (mask : ℕ) :
    coefficientTwelve row mask = coefficient row mask := by
  cases row <;> simp [coefficientTwelve, coefficient, countTwelve_eq, addedLoss]

def verifiesTwelve (lo hi d beta word : ℕ) (rows : List (Row 12 × ℕ)) (lower : ℤ) : Bool :=
  verifiesWith lo hi d beta word rows lower (Erdos23Catalogue.FastResidual.independentProfiles word 12)
    coefficientTwelve

theorem verifies_of_verifiesTwelve {lo hi d beta word : ℕ} {rows : List (Row 12 × ℕ)} {lower : ℤ}
    (h : verifiesTwelve lo hi d beta word rows lower = true) : verifies lo hi d beta word rows lower :=
  verifies_of_verifiesWith (Erdos23Catalogue.FastResidual.independentProfiles_eq word 12)
    coefficientTwelve_eq h

end Erdos23Profile
