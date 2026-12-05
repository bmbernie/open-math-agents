import FlagReplayGramSymmetry
import FlagReplayCoreProof

namespace Erdos23Enumeration

theorem core_shortcutOrbit (d size : ℕ) (vs : List (ℕ × Array ℤ))
    (ranks : Array ℕ) (autos : List (List (Fin k)))
    (checked : Erd23Core.checkGramSymmetry d size vs ranks autos = true) :
    Erd23Core.shortcutOrbit d autos (Erd23Core.denseCoefficient d size vs ranks) =
      Erd23Core.orbitCoefficient autos (Erd23Core.denseCoefficient d size vs ranks) := by
  funext a b
  unfold Erd23Core.shortcutOrbit
  by_cases ha : Erd23Core.liveCode k d a = true
  · by_cases hb : Erd23Core.liveCode k d b = true
    · simp only [ha, hb, Bool.true_and, ↓reduceIte]
      have ⟨haBound, haCanon⟩ : a < d ∧ Erd23Core.canonicalCode k a = true := by simpa [Erd23Core.liveCode] using ha
      have ⟨hbBound, hbCanon⟩ : b < d ∧ Erd23Core.canonicalCode k b = true := by simpa [Erd23Core.liveCode] using hb
      unfold Erd23Core.orbitCoefficient
      have each (p : List (Fin k)) (hp : p ∈ autos) :
          Erd23Core.denseCoefficient d size vs ranks (Erd23Core.relabelPair p a)
            (Erd23Core.relabelPair p b) = Erd23Core.denseCoefficient d size vs ranks a b := by
        unfold Erd23Core.denseCoefficient
        simp only
        apply congrArg List.sum
        apply List.map_congr_left
        intro row hrow
        obtain ⟨w,v⟩ := row
        have good := (List.all_eq_true.mp (List.all_eq_true.mp checked p hp) (w,v) hrow)
        have both (s : ℤ) (hs : s*s = 1)
            (hsign : Erd23Core.checkFlagSign d size v ranks p s = true) :
            (w : ℤ) * Erd23Core.indexedFlagValue d size v ranks (Erd23Core.relabelPair p a) *
              Erd23Core.indexedFlagValue d size v ranks (Erd23Core.relabelPair p b) =
            (w : ℤ) * Erd23Core.indexedFlagValue d size v ranks a *
              Erd23Core.indexedFlagValue d size v ranks b := by
          have h1 := List.all_eq_true.mp hsign a (List.mem_range.2 haBound)
          have h2 := List.all_eq_true.mp hsign b (List.mem_range.2 hbBound)
          simp only [haCanon, if_true] at h1
          simp only [hbCanon, if_true] at h2
          have h1 := of_decide_eq_true h1
          have h2 := of_decide_eq_true h2
          rw [h1,h2]
          calc
            _ = s*s * ((w : ℤ) * Erd23Core.indexedFlagValue d size v ranks a *
              Erd23Core.indexedFlagValue d size v ranks b) := by ring
            _ = _ := by rw [hs,one_mul]
        rcases Bool.or_eq_true_iff.mp good with plus | minus
        · exact both 1 (by decide) plus
        · exact both (-1) (by decide) minus
      rw [List.map_congr_left each]
      simp
    · simp [ha,hb]
  · simp [ha]

end Erdos23Enumeration


