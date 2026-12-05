import CompactMomentOne
import RootedGraphRows

/-! Compare ordered root profiles and evaluate row contributions on compact lists. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

variable {h k : ℕ}

def compactColorEdge (a b : Option Bool) (edge : Bool) : ℤ :=
  if edge then
    match a, b with
    | some c, some d => if c = d then 2 else 0
    | _, _ => 1
  else 0

def cutColor (colors undecided profile : ℕ) : Option Bool :=
  if undecided.testBit profile then none else some (colors.testBit profile)

def compactCross (k rootColors outerColors undecided code : ℕ) : ℤ :=
  ((List.finRange k).map fun i =>
    compactColorEdge (some (rootColors.testBit i.val))
      (cutColor outerColors undecided code) (code.testBit i.val)).sum

def compactBase (P : AdjMatrix k) (rootColors : ℕ) : ℤ :=
  ((List.finRange k).map fun i => ((List.finRange k).map fun j =>
    compactColorEdge (some (rootColors.testBit i.val)) (some (rootColors.testBit j.val))
      (P i j)).sum).sum

private theorem sum_finRange (f : Fin k → ℤ) :
    ((List.finRange k).map f).sum = ∑ i, f i := by
  let F : Finset (Fin k) := ⟨List.finRange k, List.nodup_finRange k⟩
  have hF : F = univ := Finset.eq_univ_iff_forall.2 (List.mem_finRange ·)
  rw [← hF]
  rfl

private theorem sum_outside (root : Fin k ↪ Fin h) (f : Fin h → ℤ) :
    ((compactOutside (List.ofFn root)).map f).sum = ∑ x ∈ unusedVertices root, f x := by
  rw [← compactOutside_eq root]
  rfl

private theorem outside_length (root : Fin k ↪ Fin h) :
    (compactOutside (List.ofFn root)).length = (unusedVertices root).card := by
  rw [← compactOutside_eq root]
  rfl

private theorem sum_orderedPair (U : Finset (Fin h)) (f : Fin h → Fin h → ℤ) :
    orderedPairSum U f = ∑ x ∈ U, ∑ y ∈ U, if x = y then 0 else f x y := by
  unfold orderedPairSum
  apply sum_congr rfl
  intro x hx
  have he : (∑ b ∈ U.erase x, f x b) =
      ∑ b ∈ U.erase x, if x = b then 0 else f x b := by
    apply sum_congr rfl
    intro b hb
    rw [if_neg (ne_of_mem_erase hb).symm]
  rw [he]
  simpa using sum_erase_add U (fun b => if x = b then 0 else f x b) hx

/-- Compute a root cut using one adjacency code per outside vertex. -/
def compactCutTerm (A : AdjMatrix h) (roots : List (Fin h)) (P : AdjMatrix k)
    (rootColors outerColors undecided : ℕ) (R threshold : ℤ) : ℤ :=
  let outside := compactOutside roots
  let bank := outside.map fun x => (x, compactProfileCode A roots x)
  let s : ℤ := outside.length
  let base := compactBase P rootColors
  let cross := (bank.map fun x => compactCross k rootColors outerColors undecided x.2).sum
  let color := cutColor outerColors undecided
  let pairs := (bank.map fun x => (bank.map fun y =>
    if x.1 = y.1 then 0 else compactColorEdge (color x.2) (color y.2) (A x.1 y.1)).sum).sum
  s * (s - 1) * (base - 2 * threshold) + 2 * R * (s - 1) * cross + R * (R - 1) * pairs

private theorem profile_bit (A : AdjMatrix h) (root : Fin k ↪ Fin h) (x : Fin h)
    (i : Fin k) : (profileCode (rootProfile A root x)).testBit i.val = A (root i) x := by
  rw [profileCode, testBit_encodeMask]
  simp [i.isLt, rootProfile]

theorem compactCutTerm_eq (A : AdjMatrix h) (root : Fin k ↪ Fin h) (P : AdjMatrix k)
    (rootColors outerColors undecided : ℕ) (R threshold : ℤ) :
    compactCutTerm A (List.ofFn root) P rootColors outerColors undecided R threshold =
      profiledCutTerm A root P (fun i => rootColors.testBit i.val)
        (fun p => cutColor outerColors undecided (profileCode p)) R threshold := by
  let U := unusedVertices root
  let s : ℤ := U.card
  let color (x : Fin h) := cutColor outerColors undecided (profileCode (rootProfile A root x))
  let bit (i : Fin k) := rootColors.testBit i.val
  let base := ∑ i, ∑ j, compactColorEdge (some (bit i)) (some (bit j)) (P i j)
  let cross (x : Fin h) := ∑ i, compactColorEdge (some (bit i)) (color x) (A (root i) x)
  let pair (x y : Fin h) := compactColorEdge (color x) (color y) (A x y)
  have hbase : compactBase P rootColors = base := by
    simp [compactBase, base, bit, sum_finRange]
  have hcross (x : Fin h) :
      compactCross k rootColors outerColors undecided (profileCode (rootProfile A root x)) =
        cross x := by
    simp only [compactCross, sum_finRange, profile_bit, cross, color, bit]
  have left :
      compactCutTerm A (List.ofFn root) P rootColors outerColors undecided R threshold =
      s * (s - 1) * (base - 2 * threshold) +
        2 * R * (s - 1) * (∑ x ∈ U, cross x) + R * (R - 1) * orderedPairSum U pair := by
    simp only [compactCutTerm, List.map_map, Function.comp_apply, compactProfileCode_ofFn,
      outside_length, hbase, hcross, sum_outside, sum_orderedPair]
    rfl
  rw [left]
  have decode (x : Fin h) :
      (Vector.ofFn (fun x => color x)).get x = color x := by
    change (Vector.ofFn color)[x.val] = _
    rw [Vector.getElem_ofFn]
  unfold profiledCutTerm
  change _ = s * (s - 1) * (base - 2 * threshold) +
    2 * R * (s - 1) * (∑ x ∈ U, ∑ i,
      compactColorEdge (some (bit i)) ((Vector.ofFn color).get x) (A (root i) x)) +
    R * (R - 1) * orderedPairSum U (fun x y =>
      compactColorEdge ((Vector.ofFn color).get x) ((Vector.ofFn color).get y) (A x y))
  simp only [decode, cross, pair]

/-- The list-based replay of a finite conditioned cut row. -/
def RootedGraphRow.ofCutCodesCompact {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (rootGraph rootColors outerColors undecided : ℕ) : RootedGraphRow n h lo hi :=
  let row := RootedGraphRow.ofCutCodesProfiled fit rootGraph rootColors outerColors undecided
  { row with
    evaluateAt := fun B root =>
      compactCutTerm B (List.ofFn root) (matrix k rootGraph)
        rootColors outerColors undecided (n - k : ℕ) 52
    evaluate_eq := fun B => by
      change ((@univ _ (matchingFintype B k (matrix k rootGraph))).sum fun root =>
        compactCutTerm B (List.ofFn root.1) (matrix k rootGraph) rootColors outerColors
          undecided (n - k : ℕ) 52) = _
      simp only [compactCutTerm_eq]
      exact row.evaluate_eq B }

/-- The list-based replay of an order-one finite Gram row. -/
def RootedGraphRow.ofMomentOneCompact {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (word : ℕ) (table : List (ℕ × ℤ)) : RootedGraphRow n h lo hi :=
  let row := RootedGraphRow.ofMomentCodes (r := 1) fit word table
  { row with
    evaluateAt := fun B root =>
      compactMomentOneTerm n B (List.ofFn root)
        (fun a b => (table.lookup a).getD 0 * (table.lookup b).getD 0)
    evaluate_eq := fun B => by
      have hpoint (root : Fin k ↪ Fin h) :
          compactMomentOneTerm n B (List.ofFn root)
             (fun a b => (table.lookup a).getD 0 * (table.lookup b).getD 0) =
            rootedMomentTerm (r := 1) n B root (smallFlagWeight table) := by
        rw [compactMomentOneTerm_eq, blockRootExec_eq_pairs, rootedMomentTerm_eq_pairs]
        rfl
      change ((@univ _ (matchingFintype B k (matrix k word))).sum fun root =>
        compactMomentOneTerm n B (List.ofFn root.1)
          (fun a b => (table.lookup a).getD 0 * (table.lookup b).getD 0)) = _
      simp only [hpoint]
      exact row.evaluate_eq B }

/-- Evaluate a conditioned edge bound using the fixed root pattern. -/
def compactEdgeTerm (A : AdjMatrix h) (roots : List (Fin h)) (P : AdjMatrix k)
    (sign R threshold : ℤ) : ℤ :=
  let outer := compactOutside roots
  let s : ℤ := outer.length
  let base := ((List.finRange k).map fun i =>
    ((List.finRange k).map fun j => adjWeight P sign i j).sum).sum
  let cross := (outer.map fun x => (roots.map fun y => adjWeight A sign y x).sum).sum
  let pairs := (outer.map fun x => (outer.map fun y =>
    if x = y then 0 else adjWeight A sign x y).sum).sum
  s * (s - 1) * (base - threshold) + 2 * R * (s - 1) * cross + R * (R - 1) * pairs

theorem compactEdgeTerm_eq (A : AdjMatrix h) (root : Fin k ↪ Fin h) (P : AdjMatrix k)
    (hm : Matches A P root) (sign R threshold : ℤ) :
    compactEdgeTerm A (List.ofFn root) P sign R threshold =
      rootedCutTerm root R threshold (adjWeight A sign) := by
  let U := unusedVertices root
  let s : ℤ := U.card
  let w := adjWeight A sign
  have hbase :
      (∑ i, ∑ j, adjWeight P sign i j) = (∑ i, ∑ j, w (root i) (root j)) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [w, adjWeight, hm i j]
  have hcross (x : Fin h) :
      ((List.ofFn root).map (fun y => w y x)).sum = ∑ i, w (root i) x := by
    rw [List.ofFn_eq_map, List.map_map, sum_finRange]
    rfl
  have left : compactEdgeTerm A (List.ofFn root) P sign R threshold =
      s * (s - 1) * ((∑ i, ∑ j, w (root i) (root j)) - threshold) +
        2 * R * (s - 1) * (∑ x ∈ U, ∑ i, w (root i) x) +
          R * (R - 1) * orderedPairSum U w := by
    simp only [compactEdgeTerm, outside_length, sum_finRange, hbase, ← show w = adjWeight A sign
      from rfl, hcross, sum_outside, sum_orderedPair]
    rfl
  exact left

def RootedGraphRow.ofLowerCompact {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    RootedGraphRow n h lo hi :=
  let row := RootedGraphRow.ofLower fit word
  { row with
    evaluateAt := fun B root =>
      compactEdgeTerm B (List.ofFn root) (matrix k word) 1 (n - k : ℕ) (2 * lo)
    evaluate_eq := fun B => by
      refine Eq.trans ?_ (row.evaluate_eq B)
      apply sum_congr rfl
      intro root _
      exact compactEdgeTerm_eq B root.1 _ root.2 1 (n - k : ℕ) (2 * lo) }

def RootedGraphRow.ofUpperCompact {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    RootedGraphRow n h lo hi :=
  let row := RootedGraphRow.ofUpper fit word
  { row with
    evaluateAt := fun B root =>
      compactEdgeTerm B (List.ofFn root) (matrix k word) (-1) (n - k : ℕ) (-(2 * hi))
    evaluate_eq := fun B => by
      refine Eq.trans ?_ (row.evaluate_eq B)
      apply sum_congr rfl
      intro root _
      exact compactEdgeTerm_eq B root.1 _ root.2 (-1) (n - k : ℕ) (-(2 * hi)) }


end Erdos23Enumeration
