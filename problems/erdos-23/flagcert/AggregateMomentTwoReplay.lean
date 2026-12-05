import WeightedRootKeys
import ExecutableOrbitCoefficients

/-! Sum the multiplicity of a flag pair across all selected roots before scoring it. -/

namespace Erdos23Enumeration

def aggregateMomentTwoRoots (n : ℕ) (A : AdjMatrix h) (roots : List (List (Fin h)))
    (coeff : ℕ → ℕ → ℤ) : ℤ :=
  let weighted := roots.flatMap fun root =>
    (compactMomentTwoKeys A root).map fun (a, b, u) =>
      ((a, b), momentPairFactor n h root.length 2 u)
  4 * aggregateWeightedByKey weighted (fun (a, b) => coeff a b)

theorem aggregateMomentTwoRoots_eq (n : ℕ) (A : AdjMatrix h) (roots : List (List (Fin h)))
    (coeff : ℕ → ℕ → ℤ) :
    aggregateMomentTwoRoots n A roots coeff =
      (roots.map fun root => compactMomentTwoTerm n A root coeff).sum := by
  unfold aggregateMomentTwoRoots
  simp only [aggregateWeightedByKey_eq]
  induction roots with
  | nil => simp
  | cons root tail ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.sum_cons, mul_add]
    rw [ih, compactMomentTwoTerm_eq_keys]
    rfl

/-- Score one root per footprint using the orbit coefficients of each flag pair. -/
def aggregateMomentTwoOrbitBlock (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoeff : ℕ → ℕ → ℤ) : ℤ :=
  let remaining := h - (k + 4)
  (remaining.descFactorial remaining : ℤ) *
    aggregateMomentTwoRoots n A (compactRootRepresentatives A P) orbitCoeff

theorem aggregateMomentTwoOrbitBlock_eq (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoeff : ℕ → ℕ → ℤ) :
    aggregateMomentTwoOrbitBlock n A P orbitCoeff =
      compactMomentTwoOrbitBlock n A P orbitCoeff := by
  simp [aggregateMomentTwoOrbitBlock, compactMomentTwoOrbitBlock, aggregateMomentTwoRoots_eq]

def aggregateMomentTwoRootsIndexed (n : ℕ) (A : AdjMatrix h) (roots : List (List (Fin h)))
    (coeff : ℕ → ℕ → ℤ) (depth : ℕ) (index : ℕ × ℕ → ℕ) : ℤ :=
  let weighted := roots.flatMap fun root =>
    (compactMomentTwoKeys A root).map fun (a, b, u) =>
      ((a, b), momentPairFactor n h root.length 2 u)
  4 * aggregateWeightedByIndex weighted (fun (a, b) => coeff a b) depth index

theorem aggregateMomentTwoRootsIndexed_eq (n : ℕ) (A : AdjMatrix h) (roots : List (List (Fin h)))
    (coeff : ℕ → ℕ → ℤ) (depth : ℕ) (index : ℕ × ℕ → ℕ) :
    aggregateMomentTwoRootsIndexed n A roots coeff depth index =
      aggregateMomentTwoRoots n A roots coeff := by
  simp only [aggregateMomentTwoRootsIndexed, aggregateMomentTwoRoots,
    aggregateWeightedByIndex_eq, aggregateWeightedByKey_eq]


/-- Use a fixed-width key at each binary trie branch when combining orbit scores. -/
def aggregateMomentTwoOrbitBlockIndexed (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoeff : ℕ → ℕ → ℤ) : ℤ :=
  let remaining := h - (k + 4)
  let bits := 2 * k + 1
  (remaining.descFactorial remaining : ℤ) *
    aggregateMomentTwoRootsIndexed n A (compactRootRepresentatives A P) orbitCoeff
      (2 * bits) (fun (a,b) => a * 2^bits + b)

theorem aggregateMomentTwoOrbitBlockIndexed_eq (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoeff : ℕ → ℕ → ℤ) :
    aggregateMomentTwoOrbitBlockIndexed n A P orbitCoeff =
      compactMomentTwoOrbitBlock n A P orbitCoeff := by
  simp only [aggregateMomentTwoOrbitBlockIndexed, compactMomentTwoOrbitBlock,
    aggregateMomentTwoRootsIndexed_eq, aggregateMomentTwoRoots_eq]


end Erdos23Enumeration
