import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Finite rooted cut and moment inequalities.

An ordered pair from the complement of the root samples the two outer vertices
without replacement. The factors in the cut identity account for the number
of ordered pairs and for both orientations of a cross edge.
-/

namespace Erdos23Finite

open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- The sum over ordered pairs of different elements of a finite set. -/
def orderedPairSum (U : Finset V) (f : V → V → ℤ) : ℤ :=
  ∑ a ∈ U, ∑ b ∈ U.erase a, f a b

private def pairEmbeddingEquiv (U : Finset V) :
    (Fin 2 ↪ U) ≃ Σ a : U, ↥(U.erase a.1) where
  toFun e := ⟨e 0, (e 1).1, mem_erase.mpr
    ⟨fun he => (by decide : (1 : Fin 2) ≠ 0) (e.injective (Subtype.ext he)), (e 1).2⟩⟩
  invFun p := ⟨![p.1, ⟨p.2.1, mem_of_mem_erase p.2.2⟩], by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact ((mem_erase.mp p.2.2).1 (congrArg Subtype.val h).symm).elim
    · exact ((mem_erase.mp p.2.2).1 (congrArg Subtype.val h)).elim
    · rfl⟩
  left_inv e := by
    ext i
    fin_cases i <;> rfl
  right_inv := fun ⟨a, b⟩ => by
    congr

/-- Ordered pairs outside the root can be indexed by injective two-point embeddings. -/
theorem orderedPairSum_eq_embeddingSum (U : Finset V) (f : V → V → ℤ) :
    orderedPairSum U f = ∑ e : Fin 2 ↪ U, f (e 0) (e 1) := by
  classical
  let pairTerm (p : Σ a : U, ↥(U.erase a.1)) := f p.1 p.2
  have h := (pairEmbeddingEquiv U).sum_comp pairTerm
  calc
    _ = ∑ a : U, ∑ b : ↥(U.erase a.1), f a b := by
      rw [orderedPairSum, ← sum_coe_sort U (fun a => ∑ b ∈ U.erase a, f a b)]
      apply sum_congr rfl
      intro a _
      exact (sum_coe_sort (U.erase a.1) (f a.1)).symm
    _ = ∑ p, pairTerm p := (Fintype.sum_sigma pairTerm).symm
    _ = _ := h.symm

private theorem card_erase_cast (U : Finset V) {a : V} (ha : a ∈ U) :
    ((U.erase a).card : ℤ) = (U.card : ℤ) - 1 := by
  have h := card_erase_of_mem ha
  have hpos : 0 < U.card := card_pos.mpr ⟨a, ha⟩
  omega

private theorem orderedPairSum_eq_sum (U : Finset V) (f : V → V → ℤ)
    (hzero : ∀ a, f a a = 0) :
    orderedPairSum U f = ∑ a ∈ U, ∑ b ∈ U, f a b := by
  apply sum_congr rfl
  intro a ha
  simpa [hzero] using sum_erase_add U (f a) ha

private theorem orderedPairSum_left (U : Finset V) (f : V → ℤ) :
    orderedPairSum U (fun a _ => f a) = ((U.card : ℤ) - 1) * ∑ a ∈ U, f a := by
  unfold orderedPairSum
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  simp [card_erase_cast U ha]

private theorem orderedPairSum_linear (U : Finset V) (f g : V → V → ℤ) :
    orderedPairSum U (fun a b => f a b + g a b) =
      orderedPairSum U f + orderedPairSum U g := by
  simp [orderedPairSum, sum_add_distrib]

private theorem orderedPairSum_mul (U : Finset V) (c : ℤ) (f : V → V → ℤ) :
    orderedPairSum U (fun a b => c * f a b) =
      c * orderedPairSum U f := by
  simp [orderedPairSum, mul_sum]

/-- Decomposition of a symmetric weight sum across a root and its complement. -/
theorem sum_split [Fintype V] (A : Finset V) (w : V → V → ℤ)
    (hsymm : ∀ i j, w i j = w j i) :
    (∑ i, ∑ j, w i j) =
      (∑ i ∈ A, ∑ j ∈ A, w i j) +
      2 * (∑ a ∈ Aᶜ, ∑ i ∈ A, w i a) +
      ∑ a ∈ Aᶜ, ∑ b ∈ Aᶜ, w a b := by
  have split (f : V → ℤ) :
      ∑ i, f i = (∑ i ∈ A, f i) + ∑ i ∈ Aᶜ, f i := by
    simpa only [union_compl] using
      (sum_union (f := f) (disjoint_compl_right : Disjoint A Aᶜ))
  calc
    (∑ i, ∑ j, w i j) =
        (∑ i ∈ A, ∑ j, w i j) + ∑ i ∈ Aᶜ, ∑ j, w i j := split _
    _ = _ := by
      simp only [split (w _), sum_add_distrib]
      rw [sum_comm (s := A) (t := Aᶜ)]
      have hcross :
          (∑ a ∈ Aᶜ, ∑ i ∈ A, w a i) = ∑ a ∈ Aᶜ, ∑ i ∈ A, w i a :=
        sum_congr rfl fun a _ => sum_congr rfl fun i _ => hsymm a i
      rw [hcross]
      ring

/-- Each individual global cut inequality implies its rooted sample sum inequality. -/
theorem rooted_cut_sum [Fintype V] (A : Finset V) (w : V → V → ℤ)
    (hsymm : ∀ i j, w i j = w j i) (hzero : ∀ i, w i i = 0) (threshold : ℤ)
    (hle : threshold ≤ ∑ i, ∑ j, w i j) :
    0 ≤ orderedPairSum Aᶜ (fun a b =>
      (∑ i ∈ A, ∑ j ∈ A, w i j) +
        2 * ((Aᶜ : Finset V).card : ℤ) * (∑ i ∈ A, w i a) +
        ((Aᶜ : Finset V).card : ℤ) * (((Aᶜ : Finset V).card : ℤ) - 1) * w a b -
        threshold) := by
  let B := Aᶜ
  let R : ℤ := B.card
  let inner := ∑ i ∈ A, ∑ j ∈ A, w i j
  let cross a := ∑ i ∈ A, w i a
  change 0 ≤ orderedPairSum B (fun a b =>
    inner + 2 * R * cross a + R * (R - 1) * w a b - threshold)
  have heq :
      orderedPairSum B (fun a b =>
        inner + 2 * R * cross a + R * (R - 1) * w a b - threshold) =
      R * (R - 1) * ((∑ i, ∑ j, w i j) - threshold) := by
    simp only [sub_eq_add_neg, orderedPairSum_linear, orderedPairSum_left,
      orderedPairSum_mul, orderedPairSum_eq_sum B w hzero,
      sum_const, nsmul_eq_mul, ← mul_sum]
    rw [sum_split A w hsymm]
    change _ = R * (R + -1) *
      (inner + 2 * (∑ a ∈ B, cross a) + (∑ a ∈ B, ∑ b ∈ B, w a b) + -threshold)
    ring
  rw [heq]
  have hfactor : 0 ≤ R * (R - 1) := by
    by_cases h : B.card = 0
    · simp [R, h]
    · apply mul_nonneg (by dsimp [R]; omega)
      dsimp [R]
      omega
  exact mul_nonneg hfactor (sub_nonneg.mpr hle)

/-- Finite moment positivity for any real or integer profile weights, here expressed
with integer weights so that certificates can use an exact scaling. -/
theorem rooted_moment_sum (U : Finset V) (x : V → ℤ) :
    0 ≤ orderedPairSum U (fun a b =>
      ((U.card : ℤ) - 1) * (x a * x b) + x a ^ 2) := by
  let R : ℤ := U.card
  simp only [orderedPairSum_linear, orderedPairSum_mul, orderedPairSum_left]
  have hrows :
      orderedPairSum U (fun a b => x a * x b) + ∑ a ∈ U, x a ^ 2 =
        (∑ a ∈ U, x a) ^ 2 := by
    unfold orderedPairSum
    rw [← sum_add_distrib, pow_two, sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    simpa [pow_two] using sum_erase_add U (fun b => x a * x b) ha
  rw [← mul_add, hrows]
  by_cases h : U.card = 0
  · rw [card_eq_zero.mp h]
    simp
  · exact mul_nonneg (by omega) (sq_nonneg _)

/-- Split an ordered sample into a prefix and an ordered sample from its complement. -/
noncomputable def splitSample (k r : ℕ) (V : Type*) :
    (Fin (k + r) ↪ V) ≃ Σ e : Fin k ↪ V, Fin r ↪ ↥(Set.range e)ᶜ :=
  (Equiv.embeddingCongr finSumFinEquiv.symm (Equiv.refl V)).trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

omit [DecidableEq V] in
@[simp] theorem splitSample_fst {k r : ℕ} (e : Fin (k + r) ↪ V) :
    (splitSample k r V e).1 = (Fin.castAddEmb r).trans e := rfl

/-- Lifting a sample inequality to a larger sample multiplies the sum by the
constant number of order-preserving choices for the extra sample coordinates. -/
theorem sum_extendSample [Fintype V] (k r : ℕ) (f : (Fin k ↪ V) → ℤ) :
    (∑ e : Fin (k + r) ↪ V, f ((Fin.castAddEmb r).trans e)) =
      ((Fintype.card V - k).descFactorial r : ℤ) * ∑ e, f e := by
  classical
  calc
    _ = ∑ p : (Σ e : Fin k ↪ V, Fin r ↪ ↥(Set.range e)ᶜ), f p.1 := by
      simpa only [splitSample_fst] using
        (splitSample k r V).sum_comp (fun p => f p.1)
    _ = _ := by
      rw [Fintype.sum_sigma, mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]

/-- The same extension count holds for a sample placed in any specified positions. -/
theorem sum_restrictSample [Fintype V] {k r : ℕ}
    (positions : Fin k ↪ Fin (k + r)) (f : (Fin k ↪ V) → ℤ) :
    (∑ e : Fin (k + r) ↪ V, f (positions.trans e)) =
      ((Fintype.card V - k).descFactorial r : ℤ) * ∑ e, f e := by
  classical
  have hsize : Fintype.card ↥(Set.range positions)ᶜ = r := by
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
    omega
  let pad := (Fintype.equivFinOfCardEq hsize).symm.toEmbedding
  let extended := (splitSample k r (Fin (k + r))).symm ⟨positions, pad⟩
  have hprefix : (Fin.castAddEmb r).trans extended = positions := by
    rw [← splitSample_fst, Equiv.apply_symm_apply]
  let perm := extended.equivOfFiniteSelfEmbedding
  let reindex := Equiv.embeddingCongr perm.symm (Equiv.refl V)
  have hcomp (e : Fin (k + r) ↪ V) :
      (Fin.castAddEmb r).trans (reindex e) = positions.trans e := by
    rw [← hprefix]
    apply Function.Embedding.ext
    intro i
    rfl
  calc
    _ = ∑ e : Fin (k + r) ↪ V, f ((Fin.castAddEmb r).trans e) := by
      simpa only [hcomp] using reindex.sum_comp (fun e => f ((Fin.castAddEmb r).trans e))
    _ = _ := sum_extendSample k r f

omit [DecidableEq V] in
@[simp] theorem splitSample_snd_val {k r : ℕ} (e : Fin (k + r) ↪ V) (j : Fin r) :
    ((splitSample k r V e).2 j).1 = e (Fin.natAdd k j) := rfl

/-- The cut coefficient for one ordered root and two ordered outer vertices. -/
def sampleCut {k : ℕ} (R threshold : ℤ) (w : V → V → ℤ)
    (root : Fin k ↪ V) (a b : V) : ℤ :=
  (∑ i, ∑ j, w (root i) (root j)) +
    2 * R * (∑ i, w (root i) a) + R * (R - 1) * w a b - threshold

/-- Average the optimal-cut obstruction over all embeddings of a specified root
type, using distinct sample vertices throughout. -/
theorem sum_sampleCut_nonneg [Fintype V] {k : ℕ}
    (selectRoot : (Fin k ↪ V) → Prop) [DecidablePred selectRoot]
    (threshold : ℤ) (w : (Fin k ↪ V) → V → V → ℤ)
    (symm : ∀ root i j, w root i j = w root j i) (diag : ∀ root i, w root i i = 0)
    (obstruction : ∀ root, selectRoot root → threshold ≤ ∑ i, ∑ j, w root i j) :
    0 ≤ ∑ e : Fin (k + 2) ↪ V, let root := (Fin.castAddEmb 2).trans e
      if selectRoot root then sampleCut ((Fintype.card V - k : ℕ) : ℤ) threshold
        (w root) root (e (Fin.natAdd k 0)) (e (Fin.natAdd k 1)) else 0 := by
  classical
  let R : ℤ := (Fintype.card V - k : ℕ)
  let score (pair : Σ root : Fin k ↪ V, Fin 2 ↪ ↥(Set.range root)ᶜ) :=
    if selectRoot pair.1 then
      sampleCut R threshold (w pair.1) pair.1 (pair.2 0) (pair.2 1) else 0
  have hsum : 0 ≤ ∑ pair, score pair := by
    rw [Fintype.sum_sigma]
    apply sum_nonneg
    intro root _
    by_cases hs : selectRoot root
    · simp only [score, if_pos hs]
      let A : Finset V := univ.map root
      have hR : ((Aᶜ : Finset V).card : ℤ) = R := by
        simp [R, A, card_compl]
      let align : (↥(Set.range root)ᶜ : Type _) ≃ ↥(Aᶜ) :=
        Equiv.subtypeEquivProp (by ext v; simp [A])
      have hcoe (a : ↥(Set.range root)ᶜ) : (align a).1 = a.1 := rfl
      let alignEmb : (Fin 2 ↪ ↥(Set.range root)ᶜ) ≃ (Fin 2 ↪ ↥(Aᶜ)) :=
        Equiv.embeddingCongr (Equiv.refl _) align
      have halign (f : Fin 2 ↪ ↥(Set.range root)ᶜ) (i : Fin 2) :
          ((alignEmb f) i).1 = (f i).1 := hcoe _
      have hreindex := alignEmb.sum_comp (fun e =>
        sampleCut R threshold (w root) root (e 0) (e 1))
      simp only [halign] at hreindex
      rw [hreindex, ← orderedPairSum_eq_embeddingSum]
      have hmain := rooted_cut_sum A (w root) (symm root) (diag root)
        threshold (obstruction root hs)
      change 0 ≤ orderedPairSum Aᶜ (fun a b =>
        (∑ i, ∑ j, w root (root i) (root j)) +
        2 * R * (∑ i, w root (root i) a) + R * (R - 1) * w root a b - threshold)
      simpa only [hR, A, sum_map] using hmain
    · simp [score, hs]
  have hreindex := (splitSample k 2 V).sum_comp score
  rw [← hreindex] at hsum
  exact hsum

section Overlaps

variable {α β : Type*}

/-- The overlap of two internally injective samples matches some positions
of the second sample with distinct positions of the first sample. -/
abbrev Overlap (α β : Type*) :=
  { p : β → Option α // ∀ b b' a, p b = some a → p b' = some a → b = b' }

/-- The new positions in the second sample. -/
abbrev Fresh (p : Overlap α β) := { b : β // p.1 b = none }

private def mergedIndex (p : Overlap α β) (b : β) : α ⊕ Fresh p :=
  match h : p.1 b with
  | some a => Sum.inl a
  | none => Sum.inr ⟨b, h⟩

private theorem mergedIndex_some (p : Overlap α β) {b : β} {a : α}
    (h : p.1 b = some a) : mergedIndex p b = Sum.inl a := by
  unfold mergedIndex
  split <;> simp_all

private theorem mergedIndex_none (p : Overlap α β) {b : β}
    (h : p.1 b = none) : mergedIndex p b = Sum.inr ⟨b, h⟩ := by
  unfold mergedIndex
  split <;> simp_all

/-- Positions of the second sample inside the merged sample. -/
def overlapRight (p : Overlap α β) : β ↪ α ⊕ Fresh p :=
  ⟨mergedIndex p, fun b b' h => by
    cases hb : p.1 b with
    | some a =>
      cases hb' : p.1 b' with
      | some a' =>
        have haa : a = a' := by
          simpa only [mergedIndex_some p hb, mergedIndex_some p hb', Sum.inl.injEq] using h
        exact p.2 b b' a hb (haa ▸ hb')
      | none =>
        simp [mergedIndex_some p hb, mergedIndex_none p hb'] at h
    | none =>
      cases hb' : p.1 b' with
      | some a' =>
        simp [mergedIndex_none p hb, mergedIndex_some p hb'] at h
      | none =>
        simpa [mergedIndex_none p hb, mergedIndex_none p hb'] using h⟩

private theorem overlapRight_apply (p : Overlap α β) (b : β) :
    overlapRight p b = mergedIndex p b := rfl

theorem overlapRight_fresh (p : Overlap α β) (b : Fresh p) :
    overlapRight p b.1 = Sum.inr b := mergedIndex_none p b.2

omit [DecidableEq V] in
/-- Recover the overlap pattern from two samples. -/
noncomputable def overlapOf (e : α ↪ V) (f : β ↪ V) : Overlap α β := by
  classical
  let p (b : β) : Option α :=
    if h : ∃ a, e a = f b then some (Classical.choose h) else none
  refine ⟨p, ?_⟩
  intro b b' a hb hb'
  have match_eq (b : β) (hb : p b = some a) : e a = f b := by
    unfold p at hb
    split at hb
    · rename_i h
      injection hb with ha
      rw [← ha]
      exact Classical.choose_spec h
    · cases hb
  exact f.injective ((match_eq b hb).symm.trans (match_eq b' hb'))

omit [DecidableEq V] in
@[simp] theorem overlapOf_some_iff (e : α ↪ V) (f : β ↪ V) (a : α) (b : β) :
    (overlapOf e f).1 b = some a ↔ e a = f b := by
  classical
  change (if h : ∃ a, e a = f b then some (Classical.choose h) else none) = some a ↔ _
  split
  · rename_i h
    exact Option.some_inj.trans
      ⟨fun he => he ▸ Classical.choose_spec h,
        fun he => e.injective ((Classical.choose_spec h).trans he.symm)⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun he => h ⟨a, he⟩

omit [DecidableEq V] in
private def mergeSamples (e : α ↪ V) (f : β ↪ V) :
    (α ⊕ Fresh (overlapOf e f)) ↪ V where
  toFun i := match i with
    | .inl a => e a
    | .inr b => f b
  inj' := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (e.injective h)
    · have hp := (overlapOf_some_iff e f a b').mpr h
      rw [b'.2] at hp
      contradiction
    · have hp := (overlapOf_some_iff e f a' b).mpr h.symm
      rw [b.2] at hp
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (f.injective h))

omit [DecidableEq V] in
private theorem unmerge_merge_right (e : α ↪ V) (f : β ↪ V) :
    (overlapRight (overlapOf e f)).trans (mergeSamples e f) = f := by
  apply Function.Embedding.ext
  intro b
  change mergeSamples e f (overlapRight (overlapOf e f) b) = f b
  rw [overlapRight_apply]
  cases h : (overlapOf e f).1 b with
  | none =>
    rw [mergedIndex_none _ h]
    rfl
  | some a =>
    rw [mergedIndex_some _ h]
    exact (overlapOf_some_iff e f a b).mp h

omit [DecidableEq V] in
private def unmergeSamples (q : Σ p : Overlap α β, (α ⊕ Fresh p) ↪ V) :
    (α ↪ V) × (β ↪ V) :=
  (Function.Embedding.inl.trans q.2, (overlapRight q.1).trans q.2)

omit [DecidableEq V] in
private theorem overlap_unmerge (p : Overlap α β) (g : (α ⊕ Fresh p) ↪ V) :
    overlapOf (unmergeSamples ⟨p, g⟩).1 (unmergeSamples ⟨p, g⟩).2 = p := by
  apply Subtype.ext
  funext b
  cases h : p.1 b with
  | some a =>
    apply (overlapOf_some_iff _ _ _ _).mpr
    simp [unmergeSamples, overlapRight_apply, mergedIndex_some p h]
  | none =>
    cases hbad : (overlapOf (unmergeSamples ⟨p, g⟩).1
      (unmergeSamples ⟨p, g⟩).2).1 b with
    | none => rfl
    | some a =>
      have he := (overlapOf_some_iff _ _ _ _).mp hbad
      simp only [unmergeSamples, Function.Embedding.trans_apply, Function.Embedding.inl_apply,
        overlapRight_apply, mergedIndex_none p h] at he
      exact (Sum.inl_ne_inr (g.injective he)).elim

omit [DecidableEq V] in
/-- Two injective samples are equivalent to their overlap and one injective
sample of the union of their positions. -/
noncomputable def samplePairEquiv :
    (Σ p : Overlap α β, (α ⊕ Fresh p) ↪ V) ≃ (α ↪ V) × (β ↪ V) :=
  Equiv.ofBijective unmergeSamples ⟨by
    rintro ⟨p, g⟩ ⟨q, k⟩ h
    have hpq : p = q := by
      rw [← overlap_unmerge p g, ← overlap_unmerge q k, h]
    subst q
    congr 1
    apply Function.Embedding.ext
    rintro (a | b)
    · exact congrArg (fun s => s.1 a) h
    · have hright := congrArg (fun s => s.2 b.1) h
      simpa [unmergeSamples, overlapRight_apply, mergedIndex_none p b.2] using hright,
    fun ⟨e, f⟩ => ⟨⟨overlapOf e f, mergeSamples e f⟩,
      Prod.ext (Function.Embedding.ext (fun _ => rfl)) (unmerge_merge_right e f)⟩⟩

omit [DecidableEq V] in
/-- The exact overlap expansion of a squared sum over injective samples. -/
theorem sum_samplePair [Fintype α] [Fintype β] [Fintype V]
    [Fintype (Overlap α β)] [∀ p : Overlap α β, Fintype (Fresh p)]
    (f : (α ↪ V) → ℤ) (g : (β ↪ V) → ℤ) :
    (∑ p : Overlap α β, ∑ e : (α ⊕ Fresh p) ↪ V,
      f (Function.Embedding.inl.trans e) * g ((overlapRight p).trans e)) =
      (∑ e, f e) * ∑ e, g e := by
  classical
  let productTerm (q : Σ p : Overlap α β, (α ⊕ Fresh p) ↪ V) :=
    f (Function.Embedding.inl.trans q.2) * g ((overlapRight q.1).trans q.2)
  calc
    _ = ∑ q, productTerm q := (Fintype.sum_sigma productTerm).symm
    _ = ∑ e : (α ↪ V) × (β ↪ V), f e.1 * g e.2 := by
      exact samplePairEquiv.sum_comp (fun e => f e.1 * g e.2)
    _ = _ := by simp [Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

end Overlaps

end Erdos23Finite



