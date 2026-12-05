import FlagReplayPairOrbits
import FlagReplayProfileOrbits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Erdos23Enumeration

open Erd23Core

/-- The two incidences of each root vertex with the outside pair. -/
def pairAssignment (k : ℕ) (key : OutsideKey) : Fin k → Bool × Bool :=
  fun i => (key.left.testBit i.val, key.right.testBit i.val)

def keyFromPairAssignment {k : ℕ} (key : OutsideKey) (f : Fin k → Bool × Bool) : OutsideKey :=
  { key with left := profileCode (fun i => (f i).1), right := profileCode (fun i => (f i).2) }

private def pairLabelEquiv : Bool × Bool ≃ Fin 4 where
  toFun b := ⟨b.1.toNat + 2 * b.2.toNat, by
    obtain ⟨a, b⟩ := b
    cases a <;> cases b <;> decide⟩
  invFun i := (i.val.testBit 0, i.val.testBit 1)
  left_inv := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- Decode an incidence assignment in base four. -/
def indexedPairAssignment {k : ℕ} (i : Fin (4 ^ k)) : Fin k → Bool × Bool :=
  fun j => pairLabelEquiv.symm (finFunctionFinEquiv.symm i j)

private def pairAssignmentEquiv (k : ℕ) : (Fin k → Bool × Bool) ≃ Fin (4 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k)) pairLabelEquiv).trans finFunctionFinEquiv

theorem sum_indexedPairAssignment (k : ℕ) (value : (Fin k → Bool × Bool) → ℤ) :
    ∑ i : Fin (4 ^ k), value (indexedPairAssignment i) = ∑ f, value f :=
  (pairAssignmentEquiv k).symm.sum_comp value

private theorem relabelProfile_of_assignment (p : Equiv.Perm (Fin k)) (v : ℕ) :
    Erd23Core.relabelProfile (List.ofFn p) v = profileCode (fun i => v.testBit (p i).val) := by
  change permuteProfileList (List.ofFn p) v = _
  exact permuteProfileList_ofFn p v

theorem relabelOutsideKey_of_assignment (key : OutsideKey) (p : Equiv.Perm (Fin k)) :
    relabelOutsideKey (List.ofFn p) key = keyFromPairAssignment key (pairAssignment k key ∘ p) := by
  simp only [relabelOutsideKey, relabelProfile_of_assignment]
  rfl

private def emptyRootAutosEquiv (k : ℕ) :
    Equiv.Perm (Fin k) ≃ RootAutomorphism (Erdos23Enumeration.matrix k 0) where
  toFun p := ⟨p, by simp [Matches, Erdos23Enumeration.matrix, Erdos23Enumeration.adj]⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- For an independent root, the orbit score depends on the four incidence class sizes. -/
theorem emptyPairOrbitScore_eq (k : ℕ) (key : OutsideKey)
    (rows : List (ℕ × (OutsideKey → ℤ))) :
    pairOrbitKeyScore (prunedRoots (Erd23Core.matrix k 0) (Erd23Core.matrix k 0)) rows key =
      ∑ f : Fin k → Bool × Bool,
        if ∀ b, Fintype.card {i // f i = b} = Fintype.card {i // pairAssignment k key i = b}
        then ((∏ b, (Fintype.card {i // f i = b}).factorial : ℕ) : ℤ) *
          (rows.map fun (w, row) => (w : ℤ) * row (keyFromPairAssignment key f)).sum
        else 0 := by
  have roots : prunedRoots (Erd23Core.matrix k 0) (Erd23Core.matrix k 0) =
      compactRootLists (Erdos23Enumeration.matrix k 0) k (Erdos23Enumeration.matrix k 0) := by
    rw [core_matrix, ← degreePrunedRoots_eq]
    exact core_rootsWith _ _ _
  unfold pairOrbitKeyScore
  rw [roots, weightedScore_asSum, List.map_map, sum_compactAutos]
  rw [← (emptyRootAutosEquiv k).sum_comp]
  simp only [Function.comp_def, emptyRootAutosEquiv, relabelOutsideKey_of_assignment, one_mul]
  exact sum_labelPerm (pairAssignment k key) fun f =>
    (rows.map fun (w, row) => (w : ℤ) * row (keyFromPairAssignment key f)).sum

open Finset

def pairMultiplicity (k : ℕ) (key : OutsideKey) : ℕ :=
  ∏ b : Bool × Bool, (Fintype.card {i // pairAssignment k key i = b}).factorial

def pairAssignmentCheck {k : ℕ} (key : OutsideKey) (i : Fin (4 ^ k)) : Bool :=
  decide (∀ b, Fintype.card {v // indexedPairAssignment i v = b} =
    Fintype.card {v // pairAssignment k key v = b})

private theorem sum_pairAssignments (k : ℕ) (key : OutsideKey) (value : (Fin k → Bool × Bool) → ℤ) :
    (∑ p : Equiv.Perm (Fin k), value (pairAssignment k key ∘ p)) =
      (pairMultiplicity k key : ℤ) *
        ∑ i ∈ (univ : Finset (Fin (4 ^ k))).filter (fun i => pairAssignmentCheck key i = true),
          value (indexedPairAssignment i) := by
  rw [sum_labelPerm, ← sum_indexedPairAssignment, mul_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : ∀ b, Fintype.card {v // indexedPairAssignment i v = b} =
      Fintype.card {v // pairAssignment k key v = b}
  · have ok : pairAssignmentCheck key i = true := decide_eq_true h
    rw [if_pos h, if_pos ok]
    rw [pairMultiplicity]
    exact congrArg (fun t : ℕ => (t : ℤ) * value (indexedPairAssignment i))
      (prod_congr rfl fun b _ => congrArg Nat.factorial (h b))
  · have bad : ¬ pairAssignmentCheck key i = true := fun ok => h (of_decide_eq_true ok)
    rw [if_neg h, if_neg bad]

private theorem pairAssignmentCheck_card (k : ℕ) (key : OutsideKey) :
    ((univ : Finset (Fin (4 ^ k))).filter (fun i => pairAssignmentCheck key i = true)).card *
      pairMultiplicity k key = k.factorial := by
  have eq := sum_pairAssignments k key (fun _ => (1 : ℤ))
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_perm, Fintype.card_fin,
    mul_one] at eq
  exact_mod_cast (mul_comm _ _).trans eq.symm

/-- Check a complete list of contributing incidence assignments using its length. -/
theorem emptyPairOrbitScore_eq_list (k : ℕ) (key : OutsideKey)
    (rows : List (ℕ × (OutsideKey → ℤ))) (assignments : List (Fin (4 ^ k)))
    (distinct : assignments.Nodup)
    (valid : assignments.all (pairAssignmentCheck key) = true)
    (complete : assignments.length * pairMultiplicity k key = k.factorial) :
    pairOrbitKeyScore (prunedRoots (Erd23Core.matrix k 0) (Erd23Core.matrix k 0)) rows key =
      (pairMultiplicity k key : ℤ) * (assignments.map fun i =>
        (rows.map fun (w, row) => (w : ℤ) * row
          (keyFromPairAssignment key (indexedPairAssignment i))).sum).sum := by
  let allowed := (univ : Finset (Fin (4 ^ k))).filter (fun i => pairAssignmentCheck key i = true)
  have included : assignments.toFinset ⊆ allowed := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, List.all_eq_true.mp valid i (List.mem_toFinset.mp hi)⟩
  have weight_pos : 0 < pairMultiplicity k key := prod_pos fun _ _ => Nat.factorial_pos _
  have card_same : assignments.length = allowed.card := by
    apply Nat.eq_of_mul_eq_mul_right weight_pos
    exact complete.trans (pairAssignmentCheck_card k key).symm
  have every : assignments.toFinset = allowed :=
    eq_of_subset_of_card_le included (by rw [List.toFinset_card_of_nodup distinct, card_same])
  let value (f : Fin k → Bool × Bool) :=
    (rows.map fun (w, row) => (w : ℤ) * row (keyFromPairAssignment key f)).sum
  calc
    _ = ∑ q : Equiv.Perm (Fin k), value (pairAssignment k key ∘ q) :=
      (emptyPairOrbitScore_eq k key rows).trans (sum_labelPerm (pairAssignment k key) value).symm
    _ = (pairMultiplicity k key : ℤ) * ∑ i ∈ allowed, value (indexedPairAssignment i) :=
      sum_pairAssignments k key value
    _ = _ := by rw [← every, List.sum_toFinset _ distinct]

end Erdos23Enumeration
