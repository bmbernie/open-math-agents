import FlagReplayCore
import CompactRootRepresentatives
import DegreePrunedRootReplay

/-! Remove duplicate root footprints with a numeric bitset. -/
namespace Erdos23Enumeration

private def uniqueKeys (key : α → ℕ) (seen : ℕ) : List α → List α
  | [] => []
  | vertex :: rest =>
    if seen.testBit (key vertex) then uniqueKeys key seen rest
    else vertex :: uniqueKeys key (seen ||| (1 <<< key vertex)) rest

private theorem setBit_word (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = decide (j = i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; by_cases eq : j = i <;> simp [eq, Ne.symm]

private theorem uniqueKeys_eq (key : α → ℕ) (seen : ℕ) (items : List α) :
    uniqueKeys key seen items =
      (items.filter fun item => !(seen.testBit (key item))).eraseDupsBy
        (fun x y => key x == key y) := by
  induction items generalizing seen with
  | nil => rfl
  | cons v rest ih =>
    cases bit : seen.testBit (key v)
    · simp only [uniqueKeys, bit, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.filter_cons, List.eraseDupsBy_cons, ih]
      rw [List.filter_filter]
      congr 2
      apply List.filter_congr
      intro x _
      rw [Nat.testBit_or, setBit_word]
      by_cases eq : key x = key v <;> simp [eq]
    · simp [uniqueKeys, bit, ih]

/-- Keep one ordered root for each footprint by checking its bitmap once. -/
def fastRootRepresentatives (A : AdjMatrix h) (P : AdjMatrix k) : List (List (Fin h)) :=
  uniqueKeys rootBitmap 0 (compactRootLists A k P)

theorem fastRootRepresentatives_eq (A : AdjMatrix h) (P : AdjMatrix k) :
    fastRootRepresentatives A P = compactRootRepresentatives A P := by
  unfold fastRootRepresentatives
  rw [uniqueKeys_eq]
  change ((compactRootLists A k P).filter _).eraseDupsBy _ = (compactRootLists A k P).eraseDupsBy _
  simp

private theorem core_uniqueKeys_eq (key : α → ℕ) (seen : ℕ) (items : List α) :
    Erd23Core.uniqueKeys key seen items = uniqueKeys key seen items := by
  induction items generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    by_cases bit : seen.testBit (key x) <;>
      simp [Erd23Core.uniqueKeys, uniqueKeys, bit, ih]

theorem core_fastRepresentatives (A : AdjMatrix h) (P : AdjMatrix k) :
    Erd23Core.representatives A P = fastRootRepresentatives A P := by
  have roots : Erd23Core.prunedRoots A P = compactRootLists A k P := by
    rw [← degreePrunedRoots_eq]
    exact core_rootsWith A P _
  unfold Erd23Core.representatives fastRootRepresentatives
  rw [roots, core_uniqueKeys_eq]
  rfl

end Erdos23Enumeration


