import OrbitMomentGroup

/-! Split the root footprints of a two-extension block into bounded replay windows. -/
namespace Erdos23Enumeration

open Finset

private theorem sum_rootWindows {α : Type*} (value : α → ℤ) (items : List α)
    (width windows : ℕ) (covered : items.length ≤ width * windows) :
    (∑ j ∈ range windows, (((items.drop (width * j)).take width).map value).sum) =
      (items.map value).sum := by
  induction windows generalizing items with
  | zero =>
    have lengthZero : items.length = 0 := by simpa using covered
    simp [List.length_eq_zero_iff.mp lengthZero]
  | succ windows ih =>
    rw [sum_range_succ']
    have dropCovered : (items.drop width).length ≤ width * windows := by
      rw [List.length_drop]
      rw [Nat.mul_succ] at covered
      omega
    have shifted (j : ℕ) : items.drop (width * (j + 1)) = (items.drop width).drop (width * j) := by
      rw [List.drop_drop, Nat.mul_succ, Nat.add_comm width]
    simp_rw [shifted]
    rw [ih (items.drop width) dropCovered, Nat.mul_zero, List.drop_zero, add_comm, ← List.sum_append, ← List.map_append,
      List.take_append_drop]

private def orbitWindowCore {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoefficient : ℕ → ℕ → ℤ) (width j : ℕ) : ℤ :=
  let left := h - (k + 4)
  let bits := 2 * k + 1
  let roots := ((compactRootRepresentatives B P).drop (width * j)).take width
  (left.descFactorial left : ℤ) * aggregateMomentTwoRootsIndexed n B roots orbitCoefficient
    (2 * bits) (fun (a,b) => a * 2^bits + b)

/-- Evaluate one portion of a symmetric host's root-footprint list. -/
def orbitMomentTwoWindow {h k d : ℕ} [NeZero d] (n : ℕ) (B : AdjMatrix h) (P : AdjMatrix k)
    (coefficient : Fin d → Fin d → ℤ) (width j : ℕ) : ℤ :=
  orbitWindowCore n B P
    (listAveragedTwo P (fun a b => coefficient (Fin.ofNat d a) (Fin.ofNat d b))) width j

private theorem orbitWindowCore_sum {h k : ℕ} (n : ℕ) (B : AdjMatrix h) (P : AdjMatrix k)
    (orbitCoefficient : ℕ → ℕ → ℤ) (width windows : ℕ)
    (covered : (compactRootRepresentatives B P).length ≤ width * windows) :
    (∑ j ∈ range windows, orbitWindowCore n B P orbitCoefficient width j) =
      aggregateMomentTwoOrbitBlockIndexed n B P orbitCoefficient := by
  unfold orbitWindowCore aggregateMomentTwoOrbitBlockIndexed
  simp only [aggregateMomentTwoRootsIndexed_eq, aggregateMomentTwoRoots_eq, ← mul_sum]
  rw [sum_rootWindows _ _ width windows covered]

/-- Reassemble the score from all windows when they cover the root footprints. -/
theorem EvaluatedRootGroup.orbitMomentTwo_sum_windows {n h lo hi k d : ℕ} [NeZero d]
    (word : ℕ) (fit : k + 4 ≤ h) (bound : FlagCodeBound k 2 d) (rows : MomentBlockRows)
    (coefficient : Fin d → Fin d → ℤ) (checked : coefficient = momentCoefficient rows)
    (B : AdjMatrix h) (roots : RootSource B k word) (symmetry : Symmetric B)
    (width windows : ℕ)
    (covered : (compactRootRepresentatives B (matrix k word)).length ≤ width * windows) :
    (EvaluatedRootGroup.orbitMomentTwo (n := n) (lo := lo) (hi := hi)
      word fit bound rows coefficient checked).evaluate B roots =
      ∑ j ∈ range windows, orbitMomentTwoWindow n B (matrix k word) coefficient width j := by
  simp only [orbitMomentTwoWindow]
  rw [orbitWindowCore_sum n B (matrix k word) _ width windows covered]
  let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
  change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed n B (matrix k word)
      (listAveragedTwo (matrix k word) (fun a b => coefficient (Fin.ofNat d a) (Fin.ofNat d b)))
    else momentBlockExec n B roots bound coefficient) = _
  rw [if_pos symmetry]

end Erdos23Enumeration
