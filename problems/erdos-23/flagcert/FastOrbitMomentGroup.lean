import AggregateMomentTwoReplay
import FastRootRepresentatives
import CertifiedBlockGroup

/-! Evaluate a two-extension moment block using root automorphisms and indexed flag counts. -/
namespace Erdos23Enumeration

def fastOrbitBlock (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoeff : ℕ → ℕ → ℤ) : ℤ :=
  let remaining := h - (k + 4)
  (remaining.descFactorial remaining : ℤ) *
    aggregateMomentTwoRootsIndexed n A (fastRootRepresentatives A P) orbitCoeff
      8 (fun (a,b) => 31 * a + b)

private theorem fastOrbitBlock_eq (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoeff : ℕ → ℕ → ℤ) :
    fastOrbitBlock n A P orbitCoeff = compactMomentTwoOrbitBlock n A P orbitCoeff := by
  simp only [fastOrbitBlock, compactMomentTwoOrbitBlock, fastRootRepresentatives_eq,
    aggregateMomentTwoRootsIndexed_eq, aggregateMomentTwoRoots_eq]

def fastOrbitMomentTwoExec {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (coefficient : Fin d → Fin d → ℤ) : ℤ :=
  let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
  if Symmetric B then
    fastOrbitBlock n B (matrix k word)
      (listAveragedTwo (matrix k word) (fun a b => coefficient (Fin.ofNat d a) (Fin.ofNat d b)))
  else momentBlockExec n B roots bound coefficient

private theorem fastOrbitMomentTwoExec_eq {h k d word : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (roots : RootSource B k word)
    (bound : FlagCodeBound k 2 d) (coefficient : Fin d → Fin d → ℤ) :
    fastOrbitMomentTwoExec n B roots bound coefficient = momentBlockExec n B roots bound coefficient := by
  by_cases hs : Symmetric B
  · simp only [fastOrbitMomentTwoExec, if_pos hs]
    let rt : CompactRootTable B k word := ⟨compactRootLists B k (matrix k word), rfl⟩
    let c (a b : ℕ) := coefficient (Fin.ofNat d a) (Fin.ofNat d b)
    have avg : listAveragedTwo (matrix k word) c = averagedTwoCoefficients (matrix k word) c :=
      funext fun a => funext (listAveragedTwo_eq (matrix k word) c a)
    rw [fastOrbitBlock_eq,
      compactMomentTwoOrbitBlock_eq n hs rt c (listAveragedTwo (matrix k word) c) avg,
      compactMomentTwoBlock_eq n B rt roots bound]
    have identify (a : Fin d) : Fin.ofNat d a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    simp only [c, identify]
  · simp only [fastOrbitMomentTwoExec, if_neg hs]

/-- Score all rows of one two-extension block with a verified coefficient function. -/
def EvaluatedRootGroup.fastOrbitMomentTwo {n h lo hi k d : ℕ} [NeZero d] (word : ℕ)
    (fit : k + 4 ≤ h) (bound : FlagCodeBound k 2 d) (rows : MomentBlockRows)
    (coefficient : Fin d → Fin d → ℤ) (checked : coefficient = momentCoefficient rows) :
    EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows fit word rows⟩
  evaluate B roots := fastOrbitMomentTwoExec n B roots bound coefficient
  correct B roots := by
    rw [fastOrbitMomentTwoExec_eq, checked]
    exact momentBlockExec_eq B roots fit bound rows

/-- Compute the part of an orbit score whose root representatives belong to one chunk. -/
def orbitMomentChunk {h k d : ℕ} [NeZero d] (n : ℕ) (B : AdjMatrix h) (P : AdjMatrix k)
    (coefficient : Fin d → Fin d → ℤ) (chunk : List (List (Fin h))) : ℤ :=
  aggregateMomentTwoRootsIndexed n B chunk
    (listAveragedTwo P (fun a b => coefficient (Fin.ofNat d a) (Fin.ofNat d b)))
    8 (fun (a,b) => 31 * a + b)

private theorem orbitMomentChunk_flatten {h k d : ℕ} [NeZero d] (n : ℕ)
    (B : AdjMatrix h) (P : AdjMatrix k) (coefficient : Fin d → Fin d → ℤ)
    (chunks : List (List (List (Fin h)))) :
    (chunks.map (orbitMomentChunk n B P coefficient)).sum =
      orbitMomentChunk n B P coefficient chunks.flatten := by
  simp only [orbitMomentChunk, aggregateMomentTwoRootsIndexed_eq, aggregateMomentTwoRoots_eq]
  induction chunks with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append, ih, orbitMomentChunk, aggregateMomentTwoRootsIndexed_eq, aggregateMomentTwoRoots_eq]

theorem EvaluatedRootGroup.fastOrbitMomentTwo_chunks {n h lo hi k d : ℕ} [NeZero d]
    (word : ℕ) (fit : k + 4 ≤ h) (bound : FlagCodeBound k 2 d) (rows : MomentBlockRows)
    (coefficient : Fin d → Fin d → ℤ) (checked : coefficient = momentCoefficient rows)
    (B : AdjMatrix h) (roots : RootSource B k word) (symmetry : Symmetric B)
    (chunks : List (List (List (Fin h))))
    (complete : chunks.flatten = fastRootRepresentatives B (matrix k word)) :
    (EvaluatedRootGroup.fastOrbitMomentTwo (n := n) (lo := lo) (hi := hi)
      word fit bound rows coefficient checked).evaluate B roots =
      ((h - (k + 4)).descFactorial (h - (k + 4)) : ℤ) *
        (chunks.map (orbitMomentChunk n B (matrix k word) coefficient)).sum := by
  rw [orbitMomentChunk_flatten, complete]
  let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
  change fastOrbitMomentTwoExec n B roots bound coefficient = _
  simp only [fastOrbitMomentTwoExec, if_pos symmetry, fastOrbitBlock, orbitMomentChunk]

end Erdos23Enumeration



