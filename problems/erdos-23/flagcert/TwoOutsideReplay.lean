import ProfileMomentReplay
import CompactCutReplay

/-! Aggregate equal profile pairs when exactly two vertices remain outside a root. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

variable {k n lo hi word : ℕ}

structure TwoOutsideKey where
  left : ℕ
  right : ℕ
  forward : Bool
  backward : Bool
  deriving DecidableEq

def twoOutsideKey (A : AdjMatrix h) (root : List (Fin h)) : TwoOutsideKey :=
  match compactOutside root with
  | x :: y :: _ => ⟨compactProfileCode A root x, compactProfileCode A root y, A x y, A y x⟩
  | _ => ⟨0, 0, false, false⟩

private theorem outside_pair (root : Fin k ↪ Fin (k + 2)) :
    ∃ x y, compactOutside (List.ofFn root) = [x, y] ∧ x ≠ y := by
  let _ := unusedFintype root
  have hcard : Fintype.card ↥(Set.range root)ᶜ = 2 := by
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
    omega
  have hl : (compactOutside (List.ofFn root)).length = 2 := by
    calc
      _ = Fintype.card ↥(Set.range root)ᶜ := by
        rw [Fintype.card_of_subtype (p := fun x => x ∈ (Set.range root)ᶜ)
          (unusedVertices root) (mem_unusedVertices root)]
        rw [← compactOutside_eq root]
        rfl
      _ = 2 := hcard
  have hn := compactOutside_nodup (List.ofFn root)
  obtain ⟨x, y, he⟩ : ∃ x y, compactOutside (List.ofFn root) = [x, y] := by
    cases hz : compactOutside (List.ofFn root) with
    | nil => simp [hz] at hl
    | cons x xs =>
      cases xs with
      | nil => simp [hz] at hl
      | cons y ys =>
        have hy : ys = [] := by
          simpa [hz] using hl
        exact ⟨x, y, by simp [hy]⟩
  exact ⟨x, y, he, by simpa [he] using hn⟩

structure PairScoredRow (n k lo hi word : ℕ) where
  supported : {row : RootedGraphRow n (k + 2) lo hi // row.rootOrder = k ∧ row.word = word}
  evaluate : TwoOutsideKey → ℤ
  correct (B : AdjMatrix (k + 2)) (root : Fin k ↪ Fin (k + 2))
      (hm : Matches B (matrix k word) root) :
    evaluate (twoOutsideKey B (List.ofFn root)) =
      let left := k + 2 - (supported.1.rootOrder + supported.1.outerOrder)
      (left.descFactorial left : ℤ) * supported.1.evaluateAt B (supported.2.1.symm ▸ root)

def PairScoredRow.ofCut (word rootColors outerColors undecided : ℕ) :
    PairScoredRow n k lo hi word where
  supported := ⟨RootedGraphRow.ofCutCodesCompact (le_refl (k + 2))
    word rootColors outerColors undecided, rfl, rfl⟩
  evaluate key :=
    let R : ℤ := (n - k : ℕ)
    let base := compactBase (matrix k word) rootColors
    let cross := compactCross k rootColors outerColors undecided key.left +
      compactCross k rootColors outerColors undecided key.right
    let color := cutColor outerColors undecided
    let pairs := compactColorEdge (color key.left) (color key.right) key.forward +
      compactColorEdge (color key.right) (color key.left) key.backward
    2 * (base - 104) + 2 * R * cross + R * (R - 1) * pairs
  correct B root hm := by
    obtain ⟨x, y, hxy, hne⟩ := outside_pair root
    have hreverse : y ≠ x := hne.symm
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) * compactCutTerm B (List.ofFn root)
      (matrix k word) rootColors outerColors undecided (n - k : ℕ) 52
    simp [twoOutsideKey, hxy, compactCutTerm, hne, hreverse]

def PairScoredRow.ofMoment (word : ℕ) (T : List (ℕ × ℤ)) :
    PairScoredRow n k lo hi word where
  supported := ⟨RootedGraphRow.ofMomentOneCompact (le_refl (k + 2)) word T, rfl, rfl⟩
  evaluate key := profileScore n (k + 2) k (fun a b =>
    (T.lookup a).getD 0 * (T.lookup b).getD 0) [key.left, key.right]
  correct B root hm := by
    obtain ⟨x, y, hxy, _⟩ := outside_pair root
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) * compactMomentOneTerm n B (List.ofFn root) _
    simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    rw [← profileScore_eq]
    simp [twoOutsideKey, hxy]

private def pairEdgeScore (P : AdjMatrix k) (key : TwoOutsideKey) (sign R threshold : ℤ) : ℤ :=
  let base := ((List.finRange k).map fun i =>
    ((List.finRange k).map fun j => adjWeight P sign i j).sum).sum
  let cross code := ((List.finRange k).map fun i =>
    if code.testBit i.val then sign else 0).sum
  let forward := if key.forward then sign else 0
  let backward := if key.backward then sign else 0
  2 * (base - threshold) + 2 * R * (cross key.left + cross key.right) +
    R * (R - 1) * (forward + backward)

private theorem pairEdgeScore_eq (A : AdjMatrix (k + 2)) (root : Fin k ↪ Fin (k + 2))
    (P : AdjMatrix k) (sign R threshold : ℤ) :
    pairEdgeScore P (twoOutsideKey A (List.ofFn root)) sign R threshold =
      compactEdgeTerm A (List.ofFn root) P sign R threshold := by
  obtain ⟨x, y, hxy, hne⟩ := outside_pair root
  have hbit (z : Fin (k + 2)) (i : Fin k) :
      (compactProfileCode A (List.ofFn root) z).testBit i.val = A (root i) z := by
    rw [compactProfileCode_ofFn, profileCode, testBit_encodeMask]
    simp [rootProfile, i.isLt]
  have hrev : y ≠ x := hne.symm
  have hc (z : Fin (k + 2)) :
      ((List.finRange k).map fun i => if (compactProfileCode A (List.ofFn root) z).testBit
        i.val then sign else 0).sum = ((List.ofFn root).map fun a => adjWeight A sign a z).sum := by
    conv_rhs => rw [List.ofFn_eq_map]
    simp only [List.map_map, adjWeight, hbit]
    rfl
  simp [pairEdgeScore, compactEdgeTerm, twoOutsideKey, hxy, hc, adjWeight, hne, hrev]

def PairScoredRow.ofLower (word : ℕ) : PairScoredRow n k lo hi word where
  supported := ⟨RootedGraphRow.ofLowerCompact (le_refl (k + 2)) word, rfl, rfl⟩
  evaluate key := pairEdgeScore (matrix k word) key 1 (n - k : ℕ) (2 * lo)
  correct B root _ := by
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) *
      compactEdgeTerm B (List.ofFn root) (matrix k word) 1 (n - k : ℕ) (2 * lo)
    simp [pairEdgeScore_eq]

def PairScoredRow.ofUpper (word : ℕ) : PairScoredRow n k lo hi word where
  supported := ⟨RootedGraphRow.ofUpperCompact (le_refl (k + 2)) word, rfl, rfl⟩
  evaluate key := pairEdgeScore (matrix k word) key (-1) (n - k : ℕ) (-(2 * hi))
  correct B root _ := by
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) *
      compactEdgeTerm B (List.ofFn root) (matrix k word) (-1) (n - k : ℕ) (-(2 * hi))
    simp [pairEdgeScore_eq]


theorem compactOutside_pair (root : Fin k ↪ Fin (k + 2)) :
    ∃ x y, compactOutside (List.ofFn root) = [x, y] ∧ x ≠ y := outside_pair root

/-- Evaluate a mixture of cut and moment rows once per distinct outside profile pair. -/
def EvaluatedRootGroup.pairProfile {n k lo hi : ℕ} (word : ℕ)
    (rows : List (ℕ × PairScoredRow n k lo hi word)) :
    EvaluatedRootGroup n (k + 2) lo hi where
  group := ⟨k, word, rows.map fun (weight, row) => (weight, row.supported)⟩
  evaluate B _ :=
    let keys := (compactRootLists B k (matrix k word)).map (twoOutsideKey B)
    aggregateByKey keys (fun key => (rows.map fun (w, row) => (w : ℤ) * row.evaluate key).sum)
  correct B roots := by
    simp only [aggregateByKey_eq, List.map_map]
    rw [sum_compactRootLists]
    have hr : roots = matchingFintype B k (matrix k word) := Subsingleton.elim _ _
    rw [hr]
    simp only [cachedGroupedScoreExec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.map_map]
    apply sum_congr rfl
    intro root _
    simp only [Function.comp_apply]
    clear hr roots
    induction rows with
    | nil => rfl
    | cons entry rows ih =>
      obtain ⟨w, row⟩ := entry
      simp only [List.map_cons, List.sum_cons]
      rw [row.correct B root.1 root.2]
      congr 1
      exact (mul_assoc _ _ _).symm

end Erdos23Enumeration
