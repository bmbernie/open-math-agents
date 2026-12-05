import PinnedSampledScore
import CompactMomentTwo
import Mathlib.Tactic.LinearCombination

/-! An exact pinned-degree identity tested against an adjacency profile. -/

namespace Erdos23Enumeration.PinnedDegreeProfile

open Finset Erdos23Finite
open scoped BigOperators

def indicator (b : Bool) : ℤ := if b then 1 else 0

def pivotProfileTerm (t inside hit targetP targetQ : ℤ) : ℤ :=
  t * inside * targetP + t * hit * targetP + t * (t - 1) * hit * targetQ

/-- The sum of a pinned degree/profile row over the two outer positions. -/
def pivotProfileAggregate (t outer inside neighbors targets both : ℤ) : ℤ :=
  t * (outer - 1) * inside * targets + t * (outer - 1) * both +
    t * (t - 1) * (neighbors * targets - both)

def pivotProfileRaw {k : ℕ} (n delta word target : ℕ) (sign : ℤ)
    (H : AdjMatrix ((k + 1) + 2)) : ℤ :=
  let root := Fin.castAddEmb 2 (n := k + 1)
  let p := rootProfile H root (Fin.natAdd (k + 1) 0)
  let q := rootProfile H root (Fin.natAdd (k + 1) 1)
  if rootMatches word (sample H root) then
    sign * pivotProfileTerm (n - (k + 1) : ℕ) ((degree (sample H root) 0 : ℤ) - delta)
      (indicator (p 0)) (indicator (profileCode p == target)) (indicator (profileCode q == target))
  else 0

private theorem sum_first {W : Type*} [Fintype W] (f : W → ℤ)
    (hcard : 1 ≤ Fintype.card W) :
    (∑ e : Fin 2 ↪ W, f (e 0)) = ((Fintype.card W : ℤ) - 1) * ∑ x, f x := by
  let pos : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  have h := sum_restrictEmbedding pos (fun e => f (e 0))
  have h₁ : (∑ e : Fin 1 ↪ W, f (e 0)) = ∑ x, f x := (oneEmbeddingEquiv W).sum_comp f
  simpa only [pos, Function.Embedding.trans_apply, Fin.castLEEmb_apply, Fin.castLE_zero,
    Fintype.card_fin, show 2 - 1 = 1 by decide, Nat.descFactorial_one, Nat.cast_sub hcard,
    Nat.cast_one, h₁] using h

private theorem sum_offDiagonal {W : Type*} [Fintype W] [DecidableEq W] (a b : W → ℤ) :
    (∑ e : Fin 2 ↪ W, a (e 0) * b (e 1)) =
      (∑ x, a x) * (∑ y, b y) - ∑ x, a x * b x := by
  let g (p : W × W) := a p.1 * b p.2
  calc
    _ = ∑ p : {p : W × W // p.1 ≠ p.2}, g p.1 :=
      (twoEmbeddingEquiv W).sum_comp (fun p => g p.1)
    _ = ∑ p ∈ univ.filter (fun p : W × W => p.1 ≠ p.2), g p :=
      (sum_subtype _ (by simp) _).symm
    _ = ∑ x, ∑ y, if x ≠ y then a x * b y else 0 := by
      rw [sum_filter, Fintype.sum_prod_type]
    _ = _ := by
      have point (x y : W) : (if x ≠ y then a x * b y else 0) =
          a x * b y - if x = y then a x * b x else 0 := by
        by_cases h : x = y <;> simp [h]
      have diagonal (x : W) : (∑ y : W, if x = y then a x * b x else 0) = a x * b x := by
        rw [sum_ite_eq, if_pos (mem_univ x)]
      simp_rw [point, sum_sub_distrib, ← mul_sum, diagonal, ← sum_mul]

theorem sum_pivotProfileTerm_eq {W : Type*} [Fintype W] [DecidableEq W]
    (t inside : ℤ) (a b : W → ℤ) (hcard : 1 ≤ Fintype.card W) :
    (∑ e : Fin 2 ↪ W, pivotProfileTerm t inside (a (e 0)) (b (e 0)) (b (e 1))) =
      pivotProfileAggregate t (Fintype.card W) inside (∑ x, a x) (∑ x, b x)
        (∑ x, a x * b x) := by
  simp only [pivotProfileTerm, sum_add_distrib, mul_assoc]
  simp_rw [← mul_sum]
  rw [sum_first b hcard, sum_first (fun x => a x * b x) hcard, sum_offDiagonal]
  unfold pivotProfileAggregate
  ring

private theorem sum_pivotProfileTerm {W : Type*} [Fintype W] [DecidableEq W]
    (inside : ℤ) (a b : W → ℤ) (hcard : 1 ≤ Fintype.card W)
    (hexact : inside + ∑ x, a x = 0) :
    (∑ e : Fin 2 ↪ W, pivotProfileTerm (Fintype.card W) inside
      (a (e 0)) (b (e 0)) (b (e 1))) = 0 := by
  rw [sum_pivotProfileTerm_eq _ _ a b hcard]
  unfold pivotProfileAggregate
  have hz := congrArg (fun x : ℤ => (Fintype.card W : ℤ) * ((Fintype.card W : ℤ) - 1) *
    (∑ y, b y) * x) hexact
  linear_combination hz

private theorem degree_inside_add_outside {n k : ℕ} (A : AdjMatrix n)
    (root : Fin (k + 1) ↪ Fin n) :
    (degree (sample A root) 0 : ℤ) +
      (∑ x : ↥(Set.range root)ᶜ, indicator (rootProfile A root x.1 0)) = degree A (root 0) := by
  classical
  let f (x : Fin n) := indicator (A (root 0) x)
  have hf : (degree (sample A root) 0 : ℤ) = ∑ i, f (root i) := by
    unfold degree
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    cases hi : A (root 0) (root i) <;> simp [f, sample, indicator, hi]
  let R : Finset (Fin n) := univ.map root
  let align : ↥(Set.range root)ᶜ ≃ ↥(Rᶜ) := Equiv.subtypeEquivProp (by ext v; simp [R])
  have outside : (∑ x : ↥(Set.range root)ᶜ, f x.1) = ∑ x ∈ Rᶜ, f x :=
    (align.sum_comp (fun x => f x.1)).trans (sum_coe_sort _ _)
  have merged : (∑ i, f (root i)) + (∑ x ∈ Rᶜ, f x) = ∑ x, f x := by
    simpa only [R, sum_map, union_compl] using
      (sum_union (f := f) (disjoint_compl_right : Disjoint R Rᶜ)).symm
  rw [hf]
  change (∑ i, f (root i)) + (∑ x : ↥(Set.range root)ᶜ, f x.1) = _
  rw [outside, merged]
  unfold degree
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  cases hx : A (root 0) x <;> simp [f, indicator, hx]

theorem sum_pivotProfileRaw_zero {n k : ℕ} (fit : k + 3 ≤ n) (A : AdjMatrix n)
    (pivot : Fin n) (delta word target : ℕ) (hd : degree A pivot = delta) (sign : ℤ) :
    pinnedSampleSum pivot (fun e : Fin (k + 3) ↪ Fin n =>
      pivotProfileRaw n delta word target sign (sample A e)) = 0 := by
  classical
  let score (p : Σ root : Fin (k + 1) ↪ Fin n, Fin 2 ↪ ↥(Set.range root)ᶜ) : ℤ :=
    let root := p.1
    let x := (p.2 0).val
    let y := (p.2 1).val
    if root 0 = pivot ∧ rootMatches word (sample A root) then
      sign * pivotProfileTerm (n - (k + 1) : ℕ) ((degree (sample A root) 0 : ℤ) - delta)
        (indicator (rootProfile A root x 0))
        (indicator (profileCode (rootProfile A root x) == target))
        (indicator (profileCode (rootProfile A root y) == target))
    else 0
  have reindex : pinnedSampleSum pivot (fun e : Fin (k + 3) ↪ Fin n =>
      pivotProfileRaw n delta word target sign (sample A e)) =
      ∑ e : Fin ((k+1)+2) ↪ Fin n, score (splitSample (k+1) 2 (Fin n) e) := by
    unfold pinnedSampleSum
    apply sum_congr rfl
    intro e _
    have hzero : (Fin.castAddEmb 2 (n := k+1)) 0 = 0 := rfl
    have hx (j : Fin 2) : ((splitSample (k+1) 2 (Fin n) e).2 j).val = e (Fin.natAdd (k+1) j) :=
      splitSample_snd_val (k := k+1) (r := 2) e j
    simp only [pivotProfileRaw, score, sample_sample, rootProfile_sample]
    rw [hx 0, hx 1]
    simp only [splitSample_fst, Function.Embedding.trans_apply, hzero]
    by_cases hp : e 0 = pivot <;>
      by_cases hw : rootMatches word (sample A ((Fin.castAddEmb 2).trans e)) <;>
      simp only [hp, hw, if_true, if_false, and_true, and_false]
  rw [reindex, (splitSample (k+1) 2 (Fin n)).sum_comp score, Fintype.sum_sigma]
  apply sum_eq_zero
  intro root _
  by_cases hr : root 0 = pivot ∧ rootMatches word (sample A root)
  · let W := ↥(Set.range root)ᶜ
    let a (x : W) := indicator (rootProfile A root x.1 0)
    let b (x : W) := indicator (profileCode (rootProfile A root x.1) == target)
    have ht : Fintype.card W = n - (k + 1) := by
      simp only [W, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
    have hpos : 1 ≤ Fintype.card W := by rw [ht]; omega
    have hex : ((degree (sample A root) 0 : ℤ) - delta) + ∑ x : W, a x = 0 := by
      have hh := degree_inside_add_outside A root
      rw [hr.1, hd] at hh
      change ((degree (sample A root) 0 : ℤ) - delta) +
        (∑ x : W, indicator (rootProfile A root x.1 0)) = 0
      linarith
    simp only [score, hr, if_true, and_self]
    rw [← mul_sum]
    change sign * (∑ e : Fin 2 ↪ W,
      pivotProfileTerm (n - (k + 1) : ℕ) ((degree (sample A root) 0 : ℤ) - delta)
        (a (e 0)) (b (e 0)) (b (e 1))) = 0
    rw [← ht, sum_pivotProfileTerm _ a b hpos hex, mul_zero]
  · simp [score, hr]

end Erdos23Enumeration.PinnedDegreeProfile
