import AggregateMomentTwoReplay
import CertifiedBlockGroup

/-! Evaluate a two-extension moment block using root automorphisms and indexed flag counts. -/
namespace Erdos23Enumeration

private def orbitMomentTwoExec {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (coefficient : Fin d → Fin d → ℤ) : ℤ :=
  let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
  if Symmetric B then
    aggregateMomentTwoOrbitBlockIndexed n B (matrix k word)
      (listAveragedTwo (matrix k word) (fun a b => coefficient (Fin.ofNat d a) (Fin.ofNat d b)))
  else momentBlockExec n B roots bound coefficient

private theorem orbitMomentTwoExec_eq {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (coefficient : Fin d → Fin d → ℤ) :
    orbitMomentTwoExec n B roots bound coefficient = momentBlockExec n B roots bound coefficient := by
  by_cases hs : Symmetric B
  · simp only [orbitMomentTwoExec, if_pos hs]
    let rt : CompactRootTable B k word := ⟨compactRootLists B k (matrix k word), rfl⟩
    let c (a b : ℕ) := coefficient (Fin.ofNat d a) (Fin.ofNat d b)
    have avg : listAveragedTwo (matrix k word) c = averagedTwoCoefficients (matrix k word) c :=
      funext fun a => funext (listAveragedTwo_eq (matrix k word) c a)
    rw [aggregateMomentTwoOrbitBlockIndexed_eq,
      compactMomentTwoOrbitBlock_eq n hs rt c (listAveragedTwo (matrix k word) c) avg,
      compactMomentTwoBlock_eq n B rt roots bound]
    have identify (a : Fin d) : Fin.ofNat d a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    simp only [c, identify]
  · simp only [orbitMomentTwoExec, if_neg hs]

/-- Score all rows of one two-extension block with a verified coefficient function. -/
def EvaluatedRootGroup.orbitMomentTwo {n h lo hi k d : ℕ} [NeZero d] (word : ℕ)
    (fit : k + 4 ≤ h) (bound : FlagCodeBound k 2 d) (rows : MomentBlockRows)
    (coefficient : Fin d → Fin d → ℤ) (checked : coefficient = momentCoefficient rows) :
    EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows fit word rows⟩
  evaluate B roots := orbitMomentTwoExec n B roots bound coefficient
  correct B roots := by
    rw [orbitMomentTwoExec_eq, checked]
    exact momentBlockExec_eq B roots fit bound rows

end Erdos23Enumeration
