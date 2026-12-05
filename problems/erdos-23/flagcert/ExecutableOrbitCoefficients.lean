import CompactMomentOrbit

/-! Evaluate the coefficient averages using an executable root-permutation list. -/

namespace Erdos23Enumeration

open Finset

variable {k : ℕ}

private def relabelProfile (root : List (Fin k)) (word : ℕ) : ℕ :=
  root.foldr (fun i tail => Nat.bit (word.testBit i.val) tail) 0

private theorem relabelProfile_bit (root : List (Fin k)) (word pos : ℕ) :
    (relabelProfile root word).testBit pos = root[pos]?.any (fun i => word.testBit i.val) := by
  induction root generalizing pos with
  | nil => simp [relabelProfile]
  | cons i root ih =>
    cases pos with
    | zero => simp [relabelProfile]
    | succ pos => simpa [relabelProfile, Nat.testBit_bit_succ] using ih pos

private theorem relabelProfile_eq (p : Equiv.Perm (Fin k)) (word : ℕ) :
    relabelProfile (List.ofFn p) word = permuteProfileCode p word := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [relabelProfile_bit, permuteProfileCode, testBit_encodeMask]
  by_cases hj : j < k <;> simp [hj]

private def relabelPair (root : List (Fin k)) (word : ℕ) : ℕ :=
  let body := word / 2
  let a := relabelProfile root (body / 2 ^ k)
  let b := relabelProfile root (body % 2 ^ k)
  (min a b * 2 ^ k + max a b) * 2 + (word.testBit 0).toNat

private theorem relabelPair_eq (p : Equiv.Perm (Fin k)) (word : ℕ) :
    relabelPair (List.ofFn p) word = permuteTwoFlagCode p word := by
  simp only [relabelPair, relabelProfile_eq]
  rfl

private noncomputable def autoEquiv (P : AdjMatrix k) : MatchingRoot P P ≃ RootAutomorphism P where
  toFun e := ⟨e.1.equivOfFiniteSelfEmbedding, by
    simpa only [Function.Embedding.toEmbedding_equivOfFiniteSelfEmbedding] using e.2⟩
  invFun p := ⟨p.1.toEmbedding, p.2⟩
  left_inv e := Subtype.ext (Function.Embedding.toEmbedding_equivOfFiniteSelfEmbedding e.1)
  right_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl

def listAveragedTwo (P : AdjMatrix k) (coeff : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  ((compactRootLists P k P).map fun p => coeff (relabelPair p a) (relabelPair p b)).sum

theorem listAveragedTwo_eq (P : AdjMatrix k) (coeff : ℕ → ℕ → ℤ) (a b : ℕ) :
    listAveragedTwo P coeff a b = averagedTwoCoefficients P coeff a b := by
  rw [listAveragedTwo, sum_compactRootLists]
  let C (p : RootAutomorphism P) :=
    coeff (permuteTwoFlagCode p.1 a) (permuteTwoFlagCode p.1 b)
  change _ = ∑ p, C p
  rw [← (autoEquiv P).sum_comp C]
  have hi : (@univ _ (matchingFintype P k P)) = (univ : Finset (MatchingRoot P P)) :=
    congrArg (fun inst => @univ _ inst) (Subsingleton.elim _ _)
  rw [hi]
  apply sum_congr rfl
  intro e _
  let p := (autoEquiv P e).1
  have he : p.toEmbedding = e.1 := Function.Embedding.toEmbedding_equivOfFiniteSelfEmbedding e.1
  change coeff (relabelPair (List.ofFn e.1) a) (relabelPair (List.ofFn e.1) b) =
    coeff (permuteTwoFlagCode p a) (permuteTwoFlagCode p b)
  rw [← he]
  exact congrArg₂ coeff (relabelPair_eq p a) (relabelPair_eq p b)

/-- Precompute the permutation of each canonical flag code. -/
def orbitCodeMaps (P : AdjMatrix k) (d : ℕ) : List (Array ℕ) :=
  (compactRootLists P k P).map fun p => ((List.range d).map (relabelPair p)).toArray

def mappedTwoAverage (maps : List (Array ℕ)) (coeff : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  (maps.map fun p => coeff (p[a]?.getD 0) (p[b]?.getD 0)).sum

theorem mappedTwoAverage_eq (P : AdjMatrix k) (d : ℕ) (maps : List (Array ℕ))
    (mapOK : maps = orbitCodeMaps P d) (coeff : ℕ → ℕ → ℤ) (a b : Fin d) :
    mappedTwoAverage maps coeff a.val b.val = averagedTwoCoefficients P coeff a.val b.val := by
  rw [← listAveragedTwo_eq, mapOK]
  simp [mappedTwoAverage, orbitCodeMaps, listAveragedTwo, List.map_map, Function.comp_def,
    List.getElem?_range a.isLt, List.getElem?_range b.isLt]

def orbitMatrixValue (input : Array (Array ℤ)) (a b : ℕ) : ℤ :=
  (input[a]?.getD #[])[b]?.getD 0

def orbitMatrixRowOK (input : Array (Array ℤ)) (d : ℕ) (maps : List (Array ℕ))
    (coeff : ℕ → ℕ → ℤ) (a : ℕ) : Bool :=
  (List.range d).all fun b =>
    decide (orbitMatrixValue input a b = mappedTwoAverage maps coeff a b)

theorem orbitMatrixValue_eq (P : AdjMatrix k) (d : ℕ) (maps : List (Array ℕ))
    (input : Array (Array ℤ)) (coeff : ℕ → ℕ → ℤ) (mapOK : maps = orbitCodeMaps P d)
    (matrixOK : ∀ a : Fin d, orbitMatrixRowOK input d maps coeff a.val = true)
    (a b : Fin d) :
    orbitMatrixValue input a.val b.val = averagedTwoCoefficients P coeff a.val b.val := by
  rw [← mappedTwoAverage_eq P d maps mapOK coeff a b]
  exact of_decide_eq_true (List.all_eq_true.1 (matrixOK a) b.val (List.mem_range.2 b.isLt))


theorem sum_compactAutos (P : AdjMatrix k) (value : List (Fin k) → ℤ) :
    ((compactRootLists P k P).map value).sum =
      ∑ p : RootAutomorphism P, value (List.ofFn p.1) := by
  rw [sum_compactRootLists]
  let C (p : RootAutomorphism P) := value (List.ofFn p.1)
  change _ = ∑ p, C p
  rw [← (autoEquiv P).sum_comp C]
  have hi : (@univ _ (matchingFintype P k P)) = (univ : Finset (MatchingRoot P P)) :=
    congrArg (fun inst => @univ _ inst) (Subsingleton.elim _ _)
  rw [hi]
  apply sum_congr rfl
  intro e _
  let p := (autoEquiv P e).1
  have he : p.toEmbedding = e.1 := Function.Embedding.toEmbedding_equivOfFiniteSelfEmbedding e.1
  change value (List.ofFn e.1) = value (List.ofFn p)
  exact congrArg value (congrArg List.ofFn (congrArg DFunLike.coe he.symm))

end Erdos23Enumeration

