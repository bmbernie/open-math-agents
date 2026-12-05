import SparseFlagCertificate
import TwoOutsideReplay

/-! Compact evaluation of the lower-threshold cut rows. -/

namespace Erdos23Catalogue.SparseFlagCertificate

open Finset Erdos23Enumeration Erdos23Finite

def cutCompact {n h lo hi k cutoff : ℕ} (fit : k + 2 ≤ h) (hle : cutoff ≤ 52)
    (word rootColors outerColors undecided : ℕ) : RootedGraphRow n h lo hi :=
  let row := cut (n := n) (lo := lo) (hi := hi) fit hle word rootColors outerColors undecided
  { row with
    evaluateAt := fun B root =>
      compactCutTerm B (List.ofFn root) (matrix k word) rootColors outerColors undecided
        (n - k : ℕ) cutoff
    evaluate_eq := fun B => by
      refine Eq.trans ?_ (row.evaluate_eq B)
      apply sum_congr rfl
      intro root _
      exact compactCutTerm_eq B root.1 (matrix k word) rootColors outerColors undecided (n - k : ℕ) cutoff }

def cutPair {n lo hi k cutoff : ℕ} (hle : cutoff ≤ 52)
    (word rootColors outerColors undecided : ℕ) : PairScoredRow n k lo hi word where
  supported := ⟨cutCompact (le_refl (k + 2)) hle word rootColors outerColors undecided, rfl, rfl⟩
  evaluate key :=
    let R : ℤ := (n - k : ℕ)
    let base := compactBase (matrix k word) rootColors
    let cross := compactCross k rootColors outerColors undecided key.left +
      compactCross k rootColors outerColors undecided key.right
    let color := cutColor outerColors undecided
    let pairs := compactColorEdge (color key.left) (color key.right) key.forward +
      compactColorEdge (color key.right) (color key.left) key.backward
    2 * (base - 2 * cutoff) + 2 * R * cross + R * (R - 1) * pairs
  correct B root hm := by
    obtain ⟨x, y, hxy, hne⟩ := compactOutside_pair root
    have hreverse : y ≠ x := hne.symm
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) *
      compactCutTerm B (List.ofFn root) (matrix k word) rootColors outerColors undecided
        (n - k : ℕ) cutoff
    simp [twoOutsideKey, hxy, compactCutTerm, hne, hreverse]

end Erdos23Catalogue.SparseFlagCertificate
