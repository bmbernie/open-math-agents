import FlagReplayGramHalfProof
import FlagReplayGramSymmetry

namespace Erdos23Enumeration

theorem core_shortcutOrbit_symm (d : ℕ) (autos : List (List (Fin k)))
    (coeff : ℕ → ℕ → ℤ) (sym : ∀ a b, coeff a b = coeff b a) (a b : ℕ) :
    Erd23Core.shortcutOrbit d autos coeff a b = Erd23Core.shortcutOrbit d autos coeff b a := by
  unfold Erd23Core.shortcutOrbit
  rw [Bool.and_comm (Erd23Core.liveCode k d a) (Erd23Core.liveCode k d b)]
  split
  · rw [sym a b]
  · exact core_orbitCoeff_symm autos coeff sym a b

end Erdos23Enumeration
