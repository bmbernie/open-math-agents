import Mathlib.Algebra.BigOperators.Ring.List

/-! Combine repeated keys with their total integer weight. -/

namespace Erdos23Enumeration

private def addKeyWeight [DecidableEq α] (key : α) (weight : ℤ) :
    List (α × ℤ) → List (α × ℤ)
  | [] => [(key, weight)]
  | (old, tally) :: tail =>
    if old = key then (old, tally + weight) :: tail
    else (old, tally) :: addKeyWeight key weight tail

private def evaluateWeights (value : α → ℤ) (table : List (α × ℤ)) : ℤ :=
  (table.map fun (key, weight) => weight * value key).sum

private theorem evaluateWeights_addKey [DecidableEq α] (value : α → ℤ)
    (key : α) (weight : ℤ) (table : List (α × ℤ)) :
    evaluateWeights value (addKeyWeight key weight table) =
      weight * value key + evaluateWeights value table := by
  induction table with
  | nil => simp [addKeyWeight, evaluateWeights]
  | cons entry tail ih =>
    obtain ⟨old, tally⟩ := entry
    by_cases he : old = key
    · subst old
      simp only [addKeyWeight, ↓reduceIte]
      change (tally + weight) * value key + evaluateWeights value tail =
        weight * value key + (tally * value key + evaluateWeights value tail)
      rw [Int.add_mul]
      ac_rfl
    · simp only [addKeyWeight, he, ↓reduceIte]
      change tally * value old + evaluateWeights value (addKeyWeight key weight tail) =
        weight * value key + (tally * value old + evaluateWeights value tail)
      rw [ih]
      ac_rfl

/-- Total the weights of equal keys before evaluating their contribution. -/
def aggregateWeightedByKey [DecidableEq α] (pairs : List (α × ℤ)) (value : α → ℤ) : ℤ :=
  evaluateWeights value (pairs.foldl (fun state (key, weight) => addKeyWeight key weight state) [])

theorem aggregateWeightedByKey_eq [DecidableEq α] (pairs : List (α × ℤ)) (value : α → ℤ) :
    aggregateWeightedByKey pairs value = (pairs.map fun p => p.2 * value p.1).sum := by
  have loop (pairs : List (α × ℤ)) (table : List (α × ℤ)) :
      evaluateWeights value (pairs.foldl (fun state (key, weight) => addKeyWeight key weight state) table) =
        (pairs.map fun p => p.2 * value p.1).sum + evaluateWeights value table := by
    induction pairs generalizing table with
    | nil => simp
    | cons p tail ih =>
      obtain ⟨key, weight⟩ := p
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, evaluateWeights_addKey]
      ac_rfl
  simpa [aggregateWeightedByKey, evaluateWeights] using loop pairs []

private def KeyWeightTree (α : Type*) : ℕ → Type _
  | 0 => List (α × ℤ)
  | d+1 => Option (KeyWeightTree α d × KeyWeightTree α d)

private def emptyKeyWeights (α : Type*) : (d : ℕ) → KeyWeightTree α d
  | 0 => []
  | _+1 => none

private def insertKeyWeight [DecidableEq α] (index : ℕ) (key : α) (weight : ℤ) :
    (d : ℕ) → KeyWeightTree α d → KeyWeightTree α d
  | 0, table => addKeyWeight key weight table
  | d+1, table =>
    let (left, right) : KeyWeightTree α d × KeyWeightTree α d :=
      table.getD (emptyKeyWeights α d, emptyKeyWeights α d)
    if index.testBit d then some (left, insertKeyWeight index key weight d right)
    else some (insertKeyWeight index key weight d left, right)

private def evaluateWeightTree (value : α → ℤ) : (d : ℕ) → KeyWeightTree α d → ℤ
  | 0, table => evaluateWeights value table
  | _+1, none => 0
  | d+1, some (left, right) =>
    evaluateWeightTree value d left + evaluateWeightTree value d right

private theorem evaluateWeightTree_empty (value : α → ℤ) (d : ℕ) :
    evaluateWeightTree value d (emptyKeyWeights α d) = 0 := by
  cases d <;> rfl

private theorem evaluateWeightTree_insert [DecidableEq α] (value : α → ℤ)
    (index : ℕ) (key : α) (weight : ℤ) (d : ℕ) (table : KeyWeightTree α d) :
    evaluateWeightTree value d (insertKeyWeight index key weight d table) =
      weight * value key + evaluateWeightTree value d table := by
  induction d with
  | zero => exact evaluateWeights_addKey value key weight table
  | succ d ih =>
    change Option (KeyWeightTree α d × KeyWeightTree α d) at table
    cases table with
    | none =>
      cases b : index.testBit d <;>
        simp [insertKeyWeight, evaluateWeightTree, b, ih, evaluateWeightTree_empty]
    | some pair =>
      obtain ⟨left, right⟩ := pair
      cases b : index.testBit d <;>
        simp only [insertKeyWeight, evaluateWeightTree, Option.getD_some, b, Bool.false_eq_true,
          ↓reduceIte, ih] <;> ac_rfl

/-- Total the weights in a bounded binary trie before evaluating the keys. -/
def aggregateWeightedByIndex [DecidableEq α] (pairs : List (α × ℤ)) (value : α → ℤ)
    (depth : ℕ) (index : α → ℕ) : ℤ :=
  evaluateWeightTree value depth (pairs.foldl
    (fun table (key, weight) => insertKeyWeight (index key) key weight depth table)
    (emptyKeyWeights α depth))

theorem aggregateWeightedByIndex_eq [DecidableEq α] (pairs : List (α × ℤ))
    (value : α → ℤ) (depth : ℕ) (index : α → ℕ) :
    aggregateWeightedByIndex pairs value depth index =
      (pairs.map fun p => p.2 * value p.1).sum := by
  have loop (xs : List (α × ℤ)) (table : KeyWeightTree α depth) :
      evaluateWeightTree value depth (xs.foldl
        (fun table (key, weight) => insertKeyWeight (index key) key weight depth table) table) =
        (xs.map fun p => p.2 * value p.1).sum + evaluateWeightTree value depth table := by
    induction xs generalizing table with
    | nil => simp
    | cons p tail ih =>
      obtain ⟨key, weight⟩ := p
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, evaluateWeightTree_insert]
      ac_rfl
  simpa [aggregateWeightedByIndex, evaluateWeightTree_empty] using
    loop pairs (emptyKeyWeights α depth)


end Erdos23Enumeration
