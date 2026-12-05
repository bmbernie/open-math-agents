import PinnedGraphRows

/-! Lift a linear constraint on one- and two-vertex profiles to pinned samples. -/

namespace Erdos23Catalogue.PinnedLocalSampling

open Erdos23Enumeration Erdos23Finite Finset

private theorem sum_first {W : Type*} [Fintype W] [DecidableEq W] (f : W → ℤ)
    (hW : 1 ≤ Fintype.card W) :
    (∑ e : Fin 2 ↪ W, f (e 0)) = ((Fintype.card W : ℤ) - 1) * ∑ x, f x := by
  simpa [PinnedDegreeProfile.pivotProfileTerm, PinnedDegreeProfile.pivotProfileAggregate] using
    PinnedDegreeProfile.sum_pivotProfileTerm_eq 1 1 (fun _ : W => 0) f hW

private theorem sum_pair {W : Type*} [Fintype W] [DecidableEq W]
    (C : ℤ) (L : W → ℤ) (P : W → W → ℤ) (hW : 1 ≤ Fintype.card W) :
    let t := (Fintype.card W : ℤ)
    (∑ e : Fin 2 ↪ W, (C + t * L (e 0) + t * (t - 1) * P (e 0) (e 1))) =
      t * (t - 1) * (C + (∑ x, L x) + (∑ e : Fin 2 ↪ W, P (e 0) (e 1))) := by
  dsimp only
  rw [sum_add_distrib, sum_first (fun x => C + (Fintype.card W : ℤ) * L x) hW,
    sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, ← mul_sum]
  ring

/-- Evaluate a supported row on its root and two ordered outside vertices. -/
def raw {k : ℕ} (n word : ℕ) (C : ℤ) (L : (Fin (k + 1) → Bool) → ℤ)
    (P : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ)
    (B : AdjMatrix (k + 3)) : ℤ :=
  let root := Fin.castAddEmb 2 (n := k + 1)
  let a := Fin.natAdd (k + 1) (0 : Fin 2)
  let b := Fin.natAdd (k + 1) (1 : Fin 2)
  let t := ((n - (k + 1) : ℕ) : ℤ)
  if rootMatches word (sample B root) then
    C + t * L (rootProfile B root a) +
      t * (t - 1) * P (rootProfile B root a) (rootProfile B root b) (B a b)
  else 0

noncomputable def ambient {n k : ℕ} (A : AdjMatrix n) (root : Fin (k + 1) ↪ Fin n)
    (C : ℤ) (L : (Fin (k + 1) → Bool) → ℤ)
    (P : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ) : ℤ := by
  classical
  exact C + (∑ x : ↥(Set.range root)ᶜ, L (rootProfile A root x.1)) +
    (∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ,
      P (rootProfile A root (e 0).1) (rootProfile A root (e 1).1) (A (e 0).1 (e 1).1))

theorem sum_distinct {W : Type*} [Fintype W] [DecidableEq W] (f : W → W → ℤ) :
    (∑ e : Fin 2 ↪ W, f (e 0) (e 1)) = ∑ x, ∑ y, if x ≠ y then f x y else 0 := by
  let g (p : W × W) := f p.1 p.2
  calc
    _ = ∑ p : {p : W × W // p.1 ≠ p.2}, g p.1 :=
      (twoEmbeddingEquiv W).sum_comp (fun p => g p.1)
    _ = ∑ p ∈ univ.filter (fun p : W × W => p.1 ≠ p.2), g p :=
      (sum_subtype _ (by simp) _).symm
    _ = _ := by rw [sum_filter, Fintype.sum_prod_type]

noncomputable def ambientVertex {n k : ℕ} (A : AdjMatrix n) (root : Fin (k + 1) ↪ Fin n)
    (L : (Fin (k + 1) → Bool) → ℤ)
    (P : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ)
    (x : ↥(Set.range root)ᶜ) : ℤ := by
  classical
  exact L (rootProfile A root x.1) + ∑ y : ↥(Set.range root)ᶜ,
    if x ≠ y then P (rootProfile A root x.1) (rootProfile A root y.1) (A x.1 y.1) else 0

theorem ambient_nonnegative_of_vertices {n k : ℕ} (A : AdjMatrix n) (root : Fin (k + 1) ↪ Fin n)
    (C : ℤ) (L : (Fin (k + 1) → Bool) → ℤ)
    (P : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ)
    (hC : 0 ≤ C) (h : ∀ x, 0 ≤ ambientVertex A root L P x) :
    0 ≤ ambient A root C L P := by
  classical
  unfold ambient
  rw [add_assoc, sum_distinct (fun x y : ↥(Set.range root)ᶜ =>
    P (rootProfile A root x.1) (rootProfile A root y.1) (A x.1 y.1)), ← sum_add_distrib]
  exact add_nonneg hC (sum_nonneg fun x _ => h x)

theorem nonnegative {n k : ℕ} (fit : k + 3 ≤ n) (A : AdjMatrix n) (pivot : Fin n)
    (word : ℕ) (C : ℤ) (L : (Fin (k + 1) → Bool) → ℤ)
    (P : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ)
    (checked : ∀ root : Fin (k + 1) ↪ Fin n, root 0 = pivot → rootMatches word (sample A root) →
      0 ≤ ambient A root C L P) :
    0 ≤ pinnedSampleSum pivot (fun e : Fin (k + 3) ↪ Fin n => raw n word C L P (sample A e)) := by
  classical
  let score (p : Σ root : Fin (k + 1) ↪ Fin n, Fin 2 ↪ ↥(Set.range root)ᶜ) : ℤ :=
    let root := p.1
    let a := (p.2 0).1
    let b := (p.2 1).1
    let t := ((n - (k + 1) : ℕ) : ℤ)
    if root 0 = pivot ∧ rootMatches word (sample A root) then
      C + t * L (rootProfile A root a) +
        t * (t - 1) * P (rootProfile A root a) (rootProfile A root b) (A a b)
    else 0
  have reindex : pinnedSampleSum pivot (fun e : Fin (k + 3) ↪ Fin n => raw n word C L P (sample A e)) =
      ∑ e : Fin ((k + 1) + 2) ↪ Fin n, score (splitSample (k + 1) 2 (Fin n) e) := by
    unfold pinnedSampleSum
    apply sum_congr rfl
    intro e _
    have hz : (Fin.castAddEmb 2 (n := k + 1)) 0 = 0 := rfl
    have hv (i : Fin 2) : ((splitSample (k + 1) 2 (Fin n) e).2 i).1 = e (Fin.natAdd (k + 1) i) :=
      splitSample_snd_val (k := k + 1) (r := 2) e i
    simp only [raw, score, sample_sample, rootProfile_sample]
    rw [hv 0, hv 1]
    simp only [splitSample_fst, Function.Embedding.trans_apply, hz]
    by_cases hp : e 0 = pivot <;>
      by_cases hw : rootMatches word (sample A ((Fin.castAddEmb 2).trans e)) <;>
      simp only [hp, hw, if_true, if_false, and_true, and_false, sample]
  rw [reindex, (splitSample (k + 1) 2 (Fin n)).sum_comp score, Fintype.sum_sigma]
  apply sum_nonneg
  intro root _
  by_cases hr : root 0 = pivot ∧ rootMatches word (sample A root)
  · let W := ↥(Set.range root)ᶜ
    have hcard : Fintype.card W = n - (k + 1) := by
      simp only [W, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
    have hpos : 1 ≤ Fintype.card W := by rw [hcard]; omega
    let l (x : W) := L (rootProfile A root x.1)
    let p (x y : W) := P (rootProfile A root x.1) (rootProfile A root y.1) (A x.1 y.1)
    simp only [score, hr]
    change 0 ≤ ∑ e : Fin 2 ↪ W, (C + ((n - (k + 1) : ℕ) : ℤ) * l (e 0) +
      ((n - (k + 1) : ℕ) : ℤ) * (((n - (k + 1) : ℕ) : ℤ) - 1) * p (e 0) (e 1))
    rw [← hcard, sum_pair C l p hpos]
    have hcoef : 0 ≤ (Fintype.card W : ℤ) - 1 := by omega
    exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) hcoef) (checked root hr.1 hr.2)
  · simp [score, hr]

/-- Sum the pinned constraints over all choices for the first root vertex. -/
theorem sum_nonnegative {n k : ℕ} (fit : k + 3 ≤ n) (A : AdjMatrix n)
    (word : ℕ) (C : ℤ) (L : (Fin (k + 1) → Bool) → ℤ)
    (P : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) → Bool → ℤ)
    (checked : ∀ root : Fin (k + 1) ↪ Fin n, rootMatches word (sample A root) →
      0 ≤ ambient A root C L P) :
    0 ≤ ∑ e : Fin (k + 3) ↪ Fin n, raw n word C L P (sample A e) := by
  classical
  let score (e : Fin (k + 3) ↪ Fin n) := raw n word C L P (sample A e)
  have nonneg₀ (v : Fin n) : 0 ≤ pinnedSampleSum v score :=
    nonnegative fit A v word C L P (fun r _ h => checked r h)
  have total : 0 ≤ ∑ v, pinnedSampleSum v score := sum_nonneg fun v _ => nonneg₀ v
  unfold pinnedSampleSum at total
  rw [sum_comm] at total
  simpa only [sum_ite_eq, mem_univ, if_true, score] using total

/-- Multiplying two affine functions of one-vertex profiles uses the same outside
vertex on the diagonal and an ordered pair of distinct outside vertices elsewhere. -/
theorem ambient_product {n k : ℕ} (A : AdjMatrix n) (root : Fin (k + 1) ↪ Fin n)
    (c d : ℤ) (a b : (Fin (k + 1) → Bool) → ℤ) :
    ambient A root (c * d) (fun p => c * b p + d * a p + a p * b p)
        (fun p q _ => a p * b q) =
      (c + ∑ x : ↥(Set.range root)ᶜ, a (rootProfile A root x.1)) *
      (d + ∑ x : ↥(Set.range root)ᶜ, b (rootProfile A root x.1)) := by
  classical
  let W := ↥(Set.range root)ᶜ
  let a' (x : W) := a (rootProfile A root x.1)
  let b' (x : W) := b (rootProfile A root x.1)
  let m' (x : W) := c * b' x + d * a' x + a' x * b' x
  unfold ambient
  change c * d + (∑ x : W, m' x) +
    (∑ e : Fin 2 ↪ W, a' (e 0) * b' (e 1)) = (c + ∑ x : W, a' x) * (d + ∑ x : W, b' x)
  have pair : (∑ e : Fin 2 ↪ W, a' (e 0) * b' (e 1)) =
      (∑ x : W, a' x) * (∑ x : W, b' x) - ∑ x : W, a' x * b' x := by
    rw [sum_distinct (fun x y => a' x * b' y), sum_mul]
    have outside (x : W) : (∑ y : W, if x ≠ y then a' x * b' y else 0) =
        a' x * (∑ y : W, b' y) - a' x * b' x := by
      have any_y (y : W) : (if x ≠ y then a' x * b' y else 0) =
          a' x * b' y - if x = y then a' x * b' x else 0 := by
        by_cases h : x = y <;> simp [h]
      have diag : (∑ y : W, if x = y then a' x * b' x else 0) = a' x * b' x := by
        rw [sum_ite_eq, if_pos (mem_univ x)]
      simp only [any_y, sum_sub_distrib, diag, ← mul_sum]
    simp_rw [outside, sum_sub_distrib]
  rw [pair]
  simp only [m', sum_add_distrib, ← mul_sum]
  ring

end Erdos23Catalogue.PinnedLocalSampling
