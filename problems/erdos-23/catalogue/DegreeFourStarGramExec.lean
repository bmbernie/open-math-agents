import DegreeFourStarRowsExec
import FlagReplayCoreProof
import PinnedPrunedRootReplay

/-! Sum the Gram coefficients within each fixed rooted pattern before replay. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Erdos23Finite Finset

abbrev GramRows := List (ℕ × List (ℕ × ℤ))

def gramCoeff (rows : GramRows) (a b : ℕ) : ℤ :=
  (rows.map fun (w, entries) => (w : ℤ) * ((entries.lookup a).getD 0 * (entries.lookup b).getD 0)).sum

private theorem sum_map_mul_int {α : Type*} (xs : List α) (f : α → ℤ) (c : ℤ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem sum_map_add_int {α : Type*} (xs : List α) (f g : α → ℤ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc, add_left_comm]

private theorem sum_map_mapped_comm {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℤ) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_map_add_int]

private def coeffAt (entries : List (ℕ × ℤ)) (p : ℕ × ℕ) : ℤ :=
  (entries.lookup p.1).getD 0 * (entries.lookup p.2).getD 0

private theorem sum_mix (points : List ((ℕ × ℕ) × ℤ)) (rows : GramRows) :
    (points.map fun p => p.2 * gramCoeff rows p.1.1 p.1.2).sum =
      (rows.map fun p => (p.1 : ℤ) * (points.map fun t => t.2 * coeffAt p.2 t.1).sum).sum := by
  simp only [gramCoeff, coeffAt, ← sum_map_mul_int]
  rw [sum_map_mapped_comm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  ring
def oneKeys {h : ℕ} (B : AdjMatrix h) (root : List (Fin h)) : List (ℕ × ℕ × ℕ) :=
  let bank := (Erd23Core.outside root).map fun x => (x, Erd23Core.profile B root x)
  bank.flatMap fun x => bank.map fun y => (x.2, y.2, if x.1 = y.1 then 1 else 2)

private theorem oneKeys_eval {h : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (coeff : ℕ → ℕ → ℤ) :
    ((oneKeys B root).map fun (a,b,u) => Erd23Core.pairFactor n h root.length 1 u * coeff a b).sum =
      compactMomentOneTerm n B root coeff := by
  simp only [oneKeys, compactMomentOneTerm, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, core_pairFactor]
  rfl

theorem compactMomentOneTerm_eq_keys {h : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (coeff : ℕ → ℕ → ℤ) :
    compactMomentOneTerm n B root coeff =
      ((oneKeys B root).map fun (a,b,u) => Erd23Core.pairFactor n h root.length 1 u * coeff a b).sum :=
  (oneKeys_eval n B root coeff).symm

private theorem twoKeys_eval {h : ℕ} (n : ℕ) (B : AdjMatrix h) (root : List (Fin h))
    (coeff : ℕ → ℕ → ℤ) :
    4 * ((Erd23Core.twoKeys B root).map fun (a,b,u) => Erd23Core.pairFactor n h root.length 2 u *
        coeff a b).sum = compactMomentTwoTerm n B root coeff := by
  rw [compactMomentTwoTerm_eq_keys, core_twoKeys]
  simp only [core_pairFactor]

private def eventPointsFrom {h : ℕ} (n r : ℕ) (B : AdjMatrix (h + 1))
    (roots : List (List (Fin (h + 1)))) :
    List ((ℕ × ℕ) × ℤ) :=
  roots.flatMap fun root =>
    let keys := if r = 1 then oneKeys B root else Erd23Core.twoKeys B root
    keys.map fun (a,b,u) => ((a,b), Erd23Core.pairFactor n (h + 1) root.length r u)

private def eventPoints {h k : ℕ} (n word r : ℕ) (B : AdjMatrix (h + 1)) :
    List ((ℕ × ℕ) × ℤ) :=
  eventPointsFrom n r B (pinnedCompactRootLists B (matrix (k + 1) word) 0)

def fastGramOne {h k : ℕ} (n word : ℕ) (B : AdjMatrix (h + 1)) (rows : GramRows) : ℤ :=
  let left := h - (k + 2)
  (left.descFactorial left : ℤ) *
    Erd23Core.weightedScore (eventPoints (k := k) n word 1 B)
      (fun (a,b) => gramCoeff rows a b) 8 (fun (a,b) => 31*a+b)

def fastGramTwo {h k : ℕ} (n word : ℕ) (B : AdjMatrix (h + 1)) (rows : GramRows) : ℤ :=
  let left := h - (k + 4)
  (left.descFactorial left : ℤ) *
    (4 * Erd23Core.weightedScore (eventPoints (k := k) n word 2 B)
      (fun (a,b) => gramCoeff rows a b) 8 (fun (a,b) => 31*a+b))

private theorem points_one_eq {n h k : ℕ} (word : ℕ) (B : AdjMatrix (h + 1)) (entries : List (ℕ × ℤ)) :
    ((eventPoints (k := k) n word 1 B).map fun t => t.2 * coeffAt entries t.1).sum =
      pinnedCompactTermSum (k := k) B word (fun root => compactMomentOneTerm n B root
        (fun a b => coeffAt entries (a,b))) := by
  simp only [eventPoints, eventPointsFrom, pinnedCompactTermSum, if_true, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  exact oneKeys_eval n B root (fun a b => coeffAt entries (a,b))

private theorem points_two_eq {n h k : ℕ} (word : ℕ) (B : AdjMatrix (h + 1)) (entries : List (ℕ × ℤ)) :
    4 * ((eventPoints (k := k) n word 2 B).map fun t => t.2 * coeffAt entries t.1).sum =
      pinnedCompactTermSum (k := k) B word (fun root => compactMomentTwoTerm n B root
        (fun a b => coeffAt entries (a,b))) := by
  simp only [eventPoints, eventPointsFrom, pinnedCompactTermSum, Nat.reduceEqDiff, if_false,
    List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, ← sum_map_mul_int]
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  rw [sum_map_mul_int]
  exact twoKeys_eval n B root (fun a b => coeffAt entries (a,b))

theorem fastGramOne_eq {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (B : AdjMatrix (h + 1)) (rows : GramRows) :
    fastGramOne (k := k) n word B rows =
      evalPreparedRows (rows.map fun (w, entries) => (w, prepareGramOne (context := context) fit word hd entries)) B := by
  unfold fastGramOne
  rw [weightedScore_asSum, sum_mix, ← sum_map_mul_int]
  simp only [evalPreparedRows, PreparedRow.evaluate, prepareGramOne, ofGramOne, points_one_eq, List.map_map,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  simp only [coeffAt]
  ring

theorem fastGramTwo_eq {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (B : AdjMatrix (h + 1)) (rows : GramRows) :
    fastGramTwo (k := k) n word B rows =
      evalPreparedRows (rows.map fun (w, entries) => (w, prepareGramTwo (context := context) fit word hd entries)) B := by
  unfold fastGramTwo
  rw [weightedScore_asSum, sum_mix, ← sum_map_mul_int rows, ← sum_map_mul_int rows]
  simp only [evalPreparedRows, PreparedRow.evaluate, prepareGramTwo, ofGramTwo, List.map_map,
    Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  have eq := points_two_eq (n := n) (k := k) word B r.2
  simp only [coeffAt] at eq ⊢
  rw [← eq]
  ring

structure CheckedGroup (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) where
  rows : List (ℕ × PreparedRow n h context)
  evaluate : AdjMatrix (h + 1) → ℤ
  evaluate_eq (B : AdjMatrix (h + 1)) : evaluate B = evalPreparedRows rows B

def CheckedGroup.ofPlain {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (group : PreparedGroup n h context) : CheckedGroup n h context :=
  ⟨group.rows, group.evaluate, group.evaluate_eq⟩

def CheckedGroup.ofGramOne {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) : CheckedGroup n h context :=
  ⟨entries.map (fun (w, table) => (w, prepareGramOne fit word hd table)),
    (fun B => fastGramOne (k := k) n word B entries),
    (fun B => fastGramOne_eq word fit hd B entries)⟩

def CheckedGroup.ofGramTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) : CheckedGroup n h context :=
  ⟨entries.map (fun (w, table) => (w, prepareGramTwo fit word hd table)),
    (fun B => fastGramTwo (k := k) n word B entries),
    (fun B => fastGramTwo_eq word fit hd B entries)⟩

def CheckedGroup.ofPrunedPlain {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (group : PreparedGroup n h context) : CheckedGroup n h context where
  rows := group.rows
  evaluate B :=
    ((pinnedDegreePrunedRoots B group.word group.rootOrder 0).map fun root =>
      (group.rows.map fun (w, row) => (w : ℤ) * ((h - row.source.order).descFactorial
        (h - row.source.order) : ℤ) * row.evaluateAt B root).sum).sum
  evaluate_eq B := by
    rw [← group.evaluate_eq B]
    simp only [pinnedDegreePrunedRoots_eq, PreparedGroup.evaluate, pinnedCompactTermSum]

def CheckedGroup.ofPrunedGramOne {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) : CheckedGroup n h context where
  rows := (ofGramOne word fit hd entries : CheckedGroup n h context).rows
  evaluate B :=
    let left := h - (k + 2)
    (left.descFactorial left : ℤ) *
      Erd23Core.weightedScore (eventPointsFrom n 1 B (pinnedDegreePrunedRoots B word k 0))
        (fun (a,b) => gramCoeff entries a b) 8 (fun (a,b) => 31*a+b)
  evaluate_eq B := by
    rw [← (ofGramOne word fit hd entries : CheckedGroup n h context).evaluate_eq B]
    simp only [pinnedDegreePrunedRoots_eq, ofGramOne, fastGramOne, eventPoints]

def CheckedGroup.ofPrunedGramTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) : CheckedGroup n h context where
  rows := (ofGramTwo word fit hd entries : CheckedGroup n h context).rows
  evaluate B :=
    let left := h - (k + 4)
    (left.descFactorial left : ℤ) *
      (4 * Erd23Core.weightedScore (eventPointsFrom n 2 B (pinnedDegreePrunedRoots B word k 0))
        (fun (a,b) => gramCoeff entries a b) 8 (fun (a,b) => 31*a+b))
  evaluate_eq B := by
    rw [← (ofGramTwo word fit hd entries : CheckedGroup n h context).evaluate_eq B]
    simp only [pinnedDegreePrunedRoots_eq, ofGramTwo, fastGramTwo, eventPoints]

def evalCheckedGroups {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (groups : List (CheckedGroup n h context)) (B : AdjMatrix (h + 1)) : ℤ :=
  (groups.map fun group => group.evaluate B).sum

theorem evalCheckedGroups_eq {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (groups : List (CheckedGroup n h context)) (B : AdjMatrix (h + 1)) :
    evalCheckedGroups groups B = evalPreparedRows (groups.flatMap (·.rows)) B := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
    simp only [evalCheckedGroups, evalPreparedRows, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.map_append, List.sum_append]
    rw [← show (List.map (fun x => (x.1 : ℤ) * ((h - x.2.source.order).descFactorial
        (h - x.2.source.order) : ℤ) * x.2.evaluate B) group.rows).sum = group.evaluate B from
      (group.evaluate_eq B).symm]
    simpa only [evalCheckedGroups, evalPreparedRows] using congrArg (_ + ·) ih

/-- A group can score a supplied enumeration of exactly its matching roots. -/
structure RootSuppliedGroup (n h : ℕ) (context : AdjMatrix n → Fin n → Prop) where
  rootOrder : ℕ
  word : ℕ
  rows : List (ℕ × PreparedRow n h context)
  evaluateWith : AdjMatrix (h + 1) → List (List (Fin (h + 1))) → ℤ
  evaluateWith_eq (B : AdjMatrix (h + 1)) (roots : List (List (Fin (h + 1)))) :
    roots.Perm (pinnedCompactRootLists B (matrix (rootOrder + 1) word) 0) →
      evaluateWith B roots = evalPreparedRows rows B

def RootSuppliedGroup.ofPlain {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (group : PreparedGroup n h context) : RootSuppliedGroup n h context where
  rootOrder := group.rootOrder
  word := group.word
  rows := group.rows
  evaluateWith B roots := (roots.map fun root =>
    (group.rows.map fun (w, row) => (w : ℤ) * ((h - row.source.order).descFactorial
      (h - row.source.order) : ℤ) * row.evaluateAt B root).sum).sum
  evaluateWith_eq B roots perm := by
    rw [← group.evaluate_eq B, PreparedGroup.evaluate, pinnedCompactTermSum]
    exact (perm.map _).sum_eq

private theorem gramEvents_perm {h : ℕ} (n r : ℕ) (B : AdjMatrix (h + 1))
    {roots other : List (List (Fin (h + 1)))} (perm : roots.Perm other) (entries : GramRows) :
    Erd23Core.weightedScore (eventPointsFrom n r B roots) (fun (a,b) => gramCoeff entries a b)
      8 (fun (a,b) => 31*a+b) =
    Erd23Core.weightedScore (eventPointsFrom n r B other) (fun (a,b) => gramCoeff entries a b)
      8 (fun (a,b) => 31*a+b) := by
  simp only [weightedScore_asSum, eventPointsFrom]
  exact ((perm.flatMap (fun _ _ => List.Perm.refl _)).map _).sum_eq

def RootSuppliedGroup.ofGramOneWithCoefficient {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) (coefficient : ℕ → ℕ → ℤ) (correct : coefficient = gramCoeff entries) :
    RootSuppliedGroup n h context where
  rootOrder := k
  word := word
  rows := (CheckedGroup.ofGramOne word fit hd entries : CheckedGroup n h context).rows
  evaluateWith B roots :=
    let left := h - (k + 2)
    (left.descFactorial left : ℤ) *
      Erd23Core.weightedScore (eventPointsFrom n 1 B roots)
        (fun (a,b) => coefficient a b) 8 (fun (a,b) => 31*a+b)
  evaluateWith_eq B roots perm := by
    rw [← (CheckedGroup.ofGramOne word fit hd entries : CheckedGroup n h context).evaluate_eq B]
    simp only [correct, CheckedGroup.ofGramOne, fastGramOne, eventPoints, gramEvents_perm n 1 B perm entries]

def RootSuppliedGroup.ofGramOne {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) : RootSuppliedGroup n h context :=
  ofGramOneWithCoefficient word fit hd entries (gramCoeff entries) rfl

/-- The one-extension evaluator without its internal weighted-key aggregation. -/
theorem RootSuppliedGroup.ofGramOne_evaluateWith_eq_sum
    {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 2 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) (coeff : ℕ → ℕ → ℤ) (correct : coeff = gramCoeff entries)
    (B : AdjMatrix (h + 1)) (roots : List (List (Fin (h + 1)))) :
    (RootSuppliedGroup.ofGramOneWithCoefficient (n := n) (h := h) (context := context)
      word fit hd entries coeff correct).evaluateWith B roots =
      ((h - (k + 2)).descFactorial (h - (k + 2)) : ℤ) *
        (roots.map fun root => compactMomentOneTerm n B root coeff).sum := by
  simp only [RootSuppliedGroup.ofGramOneWithCoefficient, weightedScore_asSum, eventPointsFrom, if_true]
  congr 1
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  exact oneKeys_eval n B root coeff

def RootSuppliedGroup.ofGramTwoWithCoefficient {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) (coefficient : ℕ → ℕ → ℤ) (correct : coefficient = gramCoeff entries) :
    RootSuppliedGroup n h context where
  rootOrder := k
  word := word
  rows := (CheckedGroup.ofGramTwo word fit hd entries : CheckedGroup n h context).rows
  evaluateWith B roots :=
    let left := h - (k + 4)
    (left.descFactorial left : ℤ) *
      (4 * Erd23Core.weightedScore (eventPointsFrom n 2 B roots)
        (fun (a,b) => coefficient a b) 8 (fun (a,b) => 31*a+b))
  evaluateWith_eq B roots perm := by
    rw [← (CheckedGroup.ofGramTwo word fit hd entries : CheckedGroup n h context).evaluate_eq B]
    simp only [correct, CheckedGroup.ofGramTwo, fastGramTwo, eventPoints, gramEvents_perm n 2 B perm entries]

def RootSuppliedGroup.ofGramTwo {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) : RootSuppliedGroup n h context :=
  ofGramTwoWithCoefficient word fit hd entries (gramCoeff entries) rfl

/-- The two-extension evaluator without its internal weighted-key aggregation. -/
theorem RootSuppliedGroup.ofGramTwo_evaluateWith_eq_sum
    {n h k : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (word : ℕ) (fit : k + 4 ≤ h) (hd : degree (matrix (k + 1) word) 0 = 4)
    (entries : GramRows) (coeff : ℕ → ℕ → ℤ) (correct : coeff = gramCoeff entries)
    (B : AdjMatrix (h + 1)) (roots : List (List (Fin (h + 1)))) :
    (RootSuppliedGroup.ofGramTwoWithCoefficient (n := n) (h := h) (context := context)
      word fit hd entries coeff correct).evaluateWith B roots =
      ((h - (k + 4)).descFactorial (h - (k + 4)) : ℤ) *
        (roots.map fun root => compactMomentTwoTerm n B root coeff).sum := by
  simp only [RootSuppliedGroup.ofGramTwoWithCoefficient, weightedScore_asSum, eventPointsFrom,
    Nat.reduceEqDiff, if_false]
  congr 1
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def,
    ← sum_map_mul_int]
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  rw [sum_map_mul_int]
  exact twoKeys_eval n B root coeff

end Erdos23Catalogue.DegreeFourStarCoverage
