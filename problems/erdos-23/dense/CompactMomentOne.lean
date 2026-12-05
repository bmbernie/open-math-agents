import CompactRootReplay
import BlockCodeBounds

/-! Direct evaluation of the one-extension Gram blocks on root lists. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

variable {h k : ℕ}

private def encodeProfileList (roots : List (Fin h)) (bit : Fin h → Bool) : ℕ :=
  roots.foldr (fun r suffix => Nat.bit (bit r) suffix) 0

private theorem encodeProfileList_bit (roots : List (Fin h)) (bit : Fin h → Bool) (i : ℕ) :
    (encodeProfileList roots bit).testBit i = roots[i]?.any bit := by
  induction roots generalizing i with
  | nil => simp [encodeProfileList]
  | cons r roots ih =>
    cases i with
    | zero => simp [encodeProfileList]
    | succ i => simpa [encodeProfileList, Nat.testBit_bit_succ] using ih i

/-- Adjacency bits for a vertex relative to an ordered list of roots. -/
def compactProfileCode (A : AdjMatrix h) (roots : List (Fin h)) (x : Fin h) : ℕ :=
  encodeProfileList roots (A · x)

theorem compactProfileCode_ofFn (A : AdjMatrix h) (e : Fin k ↪ Fin h) (x : Fin h) :
    compactProfileCode A (List.ofFn e) x = profileCode (rootProfile A e x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [compactProfileCode, encodeProfileList_bit, profileCode, testBit_encodeMask]
  by_cases hi : i < k <;> simp [hi, rootProfile]

/-- Change the order of the coordinates of one encoded adjacency profile. -/
def permuteProfileCode (p : Equiv.Perm (Fin k)) (word : ℕ) : ℕ :=
  encodeMask k fun i => if hi : i < k then word.testBit (p ⟨i, hi⟩).val else false

def permuteProfileList (p : List (Fin k)) (word : ℕ) : ℕ :=
  encodeProfileList p (fun i => word.testBit i.val)

theorem permuteProfileList_ofFn (p : Equiv.Perm (Fin k)) (word : ℕ) :
    permuteProfileList (List.ofFn p) word = permuteProfileCode p word := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [permuteProfileList, encodeProfileList_bit, permuteProfileCode, testBit_encodeMask]
  by_cases hi : i < k <;> simp [hi]

theorem profileCode_permuteCoordinates (p : Equiv.Perm (Fin k)) (profile : Fin k → Bool) :
    profileCode (profile ∘ p) = permuteProfileCode p (profileCode profile) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k <;> simp [profileCode, permuteProfileCode, testBit_encodeMask, hi]

theorem compactProfileCode_perm (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (p : Equiv.Perm (Fin k)) (x : Fin h) :
    compactProfileCode A (List.ofFn (p.toEmbedding.trans root)) x =
      permuteProfileCode p (compactProfileCode A (List.ofFn root) x) := by
  simp only [compactProfileCode_ofFn]
  exact profileCode_permuteCoordinates p (rootProfile A root x)

theorem compactOutside_perm (root : Fin k ↪ Fin h) (p : Equiv.Perm (Fin k)) :
    compactOutside (List.ofFn (p.toEmbedding.trans root)) = compactOutside (List.ofFn root) := by
  have hr : Set.range (p.toEmbedding.trans root) = Set.range root := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p.symm i, congrArg root (p.apply_symm_apply i)⟩
  unfold compactOutside
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_ofFn', hr]

private def singleTerm (n h k : ℕ) (coeff : ℕ → ℕ → ℤ) (a b : Fin h × ℕ) : ℤ :=
  momentPairFactor n h k 1 (if a.1 = b.1 then 1 else 2) * coeff a.2 b.2

/-- Evaluate a root event by computing the code of each unused vertex once. -/
def compactMomentOneTerm (n : ℕ) (A : AdjMatrix h) (roots : List (Fin h))
    (coeff : ℕ → ℕ → ℤ) : ℤ :=
  let bank := (compactOutside roots).map fun x => (x, compactProfileCode A roots x)
  (bank.map fun a => (bank.map fun b => singleTerm n h roots.length coeff a b).sum).sum

theorem compactMomentOneTerm_perm (n : ℕ) (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (p : Equiv.Perm (Fin k)) (coeff : ℕ → ℕ → ℤ) :
    compactMomentOneTerm n A (List.ofFn (p.toEmbedding.trans root)) coeff =
      compactMomentOneTerm n A (List.ofFn root)
        (fun a b => coeff (permuteProfileCode p a) (permuteProfileCode p b)) := by
  simp only [compactMomentOneTerm, compactOutside_perm, compactProfileCode_perm, List.length_ofFn,
    List.map_map]
  rfl

theorem sum_list_map_comm {ι α : Type*} [Fintype ι] (xs : List α) (f : ι → α → ℤ) :
    (∑ i, ((xs.map (f i)).sum)) = (xs.map fun x => ∑ i, f i x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [sum_add_distrib, ih]

theorem compactMomentOneTerm_sum {ι : Type*} [Fintype ι] (n : ℕ) (A : AdjMatrix h)
    (root : List (Fin h)) (coeff : ι → ℕ → ℕ → ℤ) :
    (∑ i, compactMomentOneTerm n A root (coeff i)) =
      compactMomentOneTerm n A root (fun a b => ∑ i, coeff i a b) := by
  simp only [compactMomentOneTerm, singleTerm]
  simp_rw [sum_list_map_comm, ← mul_sum]

def oneEmbeddingEquiv (W : Type*) : (Fin 1 ↪ W) ≃ W where
  toFun e := e 0
  invFun x := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
  left_inv e := by
    apply Function.Embedding.ext
    intro i
    rw [show i = 0 from Subsingleton.elim _ _]
    rfl
  right_inv _ := rfl

private theorem singleUnion {W : Type*} [DecidableEq W] (a b : Fin 1 ↪ W) :
    flagUnionSize a b = if a 0 = b 0 then 1 else 2 := by
  have hs : (univ : Finset (Fin 1)) = {0} := by decide
  rw [flagUnionSize, hs, map_singleton, map_singleton]
  by_cases he : a 0 = b 0 <;> simp [he]

private theorem pairReindex {W : Type*} [Fintype W] (f : W → W → ℤ) :
    (∑ (a : Fin 1 ↪ W), ∑ (b : Fin 1 ↪ W), f (a 0) (b 0)) = ∑ x, ∑ y, f x y := by
  calc
    _ = ∑ x : W, ∑ (b : Fin 1 ↪ W), f x (b 0) :=
      (oneEmbeddingEquiv W).sum_comp (fun x => ∑ (b : Fin 1 ↪ W), f x (b 0))
    _ = _ := by
      apply sum_congr rfl
      intro x _
      exact (oneEmbeddingEquiv W).sum_comp (f x)

theorem compactMomentOneTerm_eq (n : ℕ) (A : AdjMatrix h) (root : Fin k ↪ Fin h)
    (coeff : ℕ → ℕ → ℤ) :
    compactMomentOneTerm n A (List.ofFn root) coeff =
      blockRootExec n A root (codeBound_one k) (fun a b => coeff a.val b.val) := by
  let _ := unusedFintype root
  let S := (Set.range root)ᶜ
  let f (x y : Fin h) := singleTerm n h k coeff
    (x, profileCode (rootProfile A root x)) (y, profileCode (rootProfile A root y))
  have hv : compactMomentOneTerm n A (List.ofFn root) coeff =
      ∑ x : S, ∑ y : S, f x.1 y.1 := by
    simp only [compactMomentOneTerm, List.map_map, compactProfileCode_ofFn,
      List.length_ofFn]
    change ((compactOutside (List.ofFn root)).map fun x =>
      ((compactOutside (List.ofFn root)).map (f x)).sum).sum = _
    rw [sum_compactOutside]
    apply sum_congr rfl
    intro x _
    exact sum_compactOutside root (f x.1)
  rw [hv, blockRootExec_eq_pairs]
  have he : (∑ x : S, ∑ y : S, f x.1 y.1) =
      ∑ a : Fin 1 ↪ S, ∑ b : Fin 1 ↪ S, f (a 0).1 (b 0).1 :=
    (pairReindex (fun (x y : S) => f x.1 y.1)).symm
  rw [he]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  -- Each flag has one vertex, so its code is just that vertex's root profile.
  simp only [f, singleTerm, singleUnion, Subtype.ext_iff]
  rfl

/-- Score a block directly from the cached lists. -/
def compactMomentOneBlock {word : ℕ} (n : ℕ) (A : AdjMatrix h)
    (roots : CompactRootTable A k word) (coeff : ℕ → ℕ → ℤ) : ℤ :=
  let remaining := h - (k + 2)
  (remaining.descFactorial remaining : ℤ) *
    (roots.lists.map fun root => compactMomentOneTerm n A root coeff).sum

theorem compactMomentOneBlock_eq {word : ℕ} (n : ℕ) (A : AdjMatrix h)
    (table : CompactRootTable A k word) (roots : RootSource A k word)
    (coeff : ℕ → ℕ → ℤ) :
    compactMomentOneBlock n A table coeff =
      momentBlockExec n A roots (codeBound_one k) (fun a b => coeff a.val b.val) := by
  unfold compactMomentOneBlock momentBlockExec
  rw [table.correct, sum_compactRootLists]
  have hr : roots = matchingFintype A k (matrix k word) := Subsingleton.elim _ _
  rw [hr]
  simp only [Nat.mul_one]
  congr 1
  apply sum_congr rfl
  intro root _
  exact compactMomentOneTerm_eq n A root.1 coeff

theorem compactMomentOneBlock_eq_fin {word : ℕ} (n : ℕ) (A : AdjMatrix h)
    (table : CompactRootTable A k word) (roots : RootSource A k word)
    (coeff : Fin (2 ^ k) → Fin (2 ^ k) → ℤ) :
    compactMomentOneBlock n A table (fun a b => coeff (Fin.ofNat (2 ^ k) a) (Fin.ofNat (2 ^ k) b)) =
      momentBlockExec n A roots (codeBound_one k) coeff := by
  have same (a : Fin (2 ^ k)) : Fin.ofNat (2 ^ k) a.val = a :=
    Fin.ext (Nat.mod_eq_of_lt a.isLt)
  simpa only [same] using compactMomentOneBlock_eq n A table roots
    (fun a b => coeff (Fin.ofNat (2 ^ k) a) (Fin.ofNat (2 ^ k) b))

end Erdos23Enumeration
