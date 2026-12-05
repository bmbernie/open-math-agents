import CompactMomentTwo
import CompactRootRepresentatives

namespace Erdos23Enumeration
open Finset

variable {h k : ℕ}

noncomputable def averagedOneCoefficients (P : AdjMatrix k) (coeff : ℕ → ℕ → ℤ)
    (a b : ℕ) : ℤ :=
  ∑ p : RootAutomorphism P, coeff (permuteProfileCode p.1 a) (permuteProfileCode p.1 b)

noncomputable def averagedTwoCoefficients (P : AdjMatrix k) (coeff : ℕ → ℕ → ℤ)
    (a b : ℕ) : ℤ :=
  ∑ p : RootAutomorphism P, coeff (permuteTwoFlagCode p.1 a) (permuteTwoFlagCode p.1 b)

def averagedOneCoefficientsExec (P : AdjMatrix k) (coeff : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  ((compactRootLists P k P).map fun p => coeff (permuteProfileList p a) (permuteProfileList p b)).sum

theorem averagedOneCoefficientsExec_eq (P : AdjMatrix k) (coeff : ℕ → ℕ → ℤ) (a b : ℕ) :
    averagedOneCoefficientsExec P coeff a b = averagedOneCoefficients P coeff a b := by
  rw [averagedOneCoefficientsExec, ← sum_rootAutomorphismLists]
  simp only [averagedOneCoefficients, permuteProfileList_ofFn]

theorem compactMomentOneSum_eq_representatives (n : ℕ) {A : AdjMatrix h} {P : AdjMatrix k}
    (reps : Finset (MatchingRoot A P))
    (unique : Set.InjOn (fun e : MatchingRoot A P => rootFootprint e.1) (reps : Set _))
    (complete : ∀ e : MatchingRoot A P, ∃ f ∈ reps, rootFootprint f.1 = rootFootprint e.1)
    (coeff : ℕ → ℕ → ℤ) :
    (∑ e : MatchingRoot A P, compactMomentOneTerm n A (List.ofFn e.1) coeff) =
      ∑ f ∈ reps, compactMomentOneTerm n A (List.ofFn f.1) (averagedOneCoefficients P coeff) := by
  rw [sum_root_representatives reps unique complete]
  apply sum_congr rfl
  intro f _
  change (∑ p : RootAutomorphism P,
    compactMomentOneTerm n A (List.ofFn (p.1.toEmbedding.trans f.1)) coeff) = _
  simp_rw [compactMomentOneTerm_perm]
  exact compactMomentOneTerm_sum n A (List.ofFn f.1)
    (fun (p : RootAutomorphism P) a b => coeff (permuteProfileCode p.1 a) (permuteProfileCode p.1 b))

theorem compactMomentTwoSum_eq_representatives (n : ℕ) {A : AdjMatrix h} {P : AdjMatrix k}
    (hsymm : Symmetric A) (reps : Finset (MatchingRoot A P))
    (unique : Set.InjOn (fun e : MatchingRoot A P => rootFootprint e.1) (reps : Set _))
    (complete : ∀ e : MatchingRoot A P, ∃ f ∈ reps, rootFootprint f.1 = rootFootprint e.1)
    (coeff : ℕ → ℕ → ℤ) :
    (∑ e : MatchingRoot A P, compactMomentTwoTerm n A (List.ofFn e.1) coeff) =
      ∑ f ∈ reps, compactMomentTwoTerm n A (List.ofFn f.1) (averagedTwoCoefficients P coeff) := by
  rw [sum_root_representatives reps unique complete]
  apply sum_congr rfl
  intro f _
  change (∑ p : RootAutomorphism P,
    compactMomentTwoTerm n A (List.ofFn (p.1.toEmbedding.trans f.1)) coeff) = _
  simp_rw [compactMomentTwoTerm_perm n hsymm]
  exact compactMomentTwoTerm_sum n A (List.ofFn f.1)
    (fun (p : RootAutomorphism P) a b => coeff (permuteTwoFlagCode p.1 a) (permuteTwoFlagCode p.1 b))

/-- Evaluate one event for each root vertex set, using automorphism-summed coefficients. -/
def compactMomentTwoOrbitBlock (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoeff : ℕ → ℕ → ℤ) : ℤ :=
  let remaining := h - (k + 4)
  (remaining.descFactorial remaining : ℤ) *
    ((compactRootRepresentatives A P).map fun root => compactMomentTwoTerm n A root orbitCoeff).sum

theorem compactMomentTwoOrbitBlock_eq {word : ℕ} (n : ℕ) {A : AdjMatrix h}
    (hsymm : Symmetric A) (table : CompactRootTable A k word)
    (coeff orbitCoeff : ℕ → ℕ → ℤ)
    (valid : orbitCoeff = averagedTwoCoefficients (matrix k word) coeff) :
    compactMomentTwoOrbitBlock n A (matrix k word) orbitCoeff = compactMomentTwoBlock n A table coeff := by
  unfold compactMomentTwoOrbitBlock compactMomentTwoBlock
  rw [table.correct, sum_compactRootLists, sum_compactRepresentatives, valid]
  rw [← compactMomentTwoSum_eq_representatives n hsymm _
    (representativeFinset_unique A _) (representativeFinset_complete A _)]
  rw [Subsingleton.elim (matchingFintype A k (matrix k word))
    (inferInstance : Fintype (MatchingRoot A (matrix k word)))]

end Erdos23Enumeration

