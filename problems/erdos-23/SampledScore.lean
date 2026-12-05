import DenseEnumeration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding

/-! Transfer a finite score certificate on induced subgraphs to the original graph. -/

namespace Erdos23Enumeration

open Finset
open scoped BigOperators

def sample {n h : ℕ} (A : AdjMatrix n) (p : Fin h ↪ Fin n) : AdjMatrix h :=
  fun i j => A (p i) (p j)

theorem sample_symm {n h : ℕ} {A : AdjMatrix n} (hA : Symmetric A) (p : Fin h ↪ Fin n) :
    Symmetric (sample A p) :=
  fun i j => hA (p i) (p j)

theorem sample_loopless {n h : ℕ} {A : AdjMatrix n} (hA : Loopless A) (p : Fin h ↪ Fin n) :
    Loopless (sample A p) :=
  fun i => hA (p i)

theorem sample_triangleFree {n h : ℕ} {A : AdjMatrix n} (hA : TriangleFree A)
    (p : Fin h ↪ Fin n) : TriangleFree (sample A p) :=
  fun i j k => hA (p i) (p j) (p k)

/-- Relabeling a sample permutes its summands in the average over injections. -/
theorem sum_sample_relabel {n h : ℕ} (A : AdjMatrix n) (p : Fin h ≃ Fin h)
    (score : AdjMatrix h → ℤ) :
    (∑ e : Fin h ↪ Fin n, score (relabel (sample A e) p)) =
      ∑ e : Fin h ↪ Fin n, score (sample A e) := by
  let reindex : (Fin h ↪ Fin n) ≃ (Fin h ↪ Fin n) :=
    { toFun e := p.toEmbedding.trans e
      invFun e := p.symm.toEmbedding.trans e
      left_inv e := by ext i; simp
      right_inv e := by ext i; simp }
  exact reindex.sum_comp (fun e => score (sample A e))

/-- Negative scores on a complete list of samples contradict a nonnegative aggregate. -/
theorem contradiction_of_sample_scores {n h : ℕ} {A : AdjMatrix n}
    (hh : h ≤ n) (hA : Symmetric A) (hl : Loopless A) (ht : TriangleFree A)
    {masks : List ℕ} (cover : Covers h 0 masks) (score : AdjMatrix h → ℤ)
    (invariant : ∀ B e, score (relabel B e) = score B)
    (checks : ∀ word ∈ masks, score (matrix h word) < 0)
    (nonnegative : 0 ≤ ∑ e : Fin h ↪ Fin n, score (sample A e)) : False := by
  have samples : (univ : Finset (Fin h ↪ Fin n)).Nonempty := ⟨Fin.castLEEmb hh, mem_univ _⟩
  have sumLt : (∑ e : Fin h ↪ Fin n, score (sample A e)) <
      ∑ _ : Fin h ↪ Fin n, (0 : ℤ) := by
    apply sum_lt_sum_of_nonempty samples
    intro e _
    obtain ⟨word, hword, _, p, hp⟩ :=
      cover (sample A e) (sample_symm hA e) (sample_loopless hl e)
        (sample_triangleFree ht e) (by simp)
    rw [← invariant (sample A e) p, hp]
    exact checks word hword
  simpa using (not_lt_of_ge nonnegative) (by simpa using sumLt)

/-- Nonnegative rows remain nonnegative after combining with nonnegative weights. -/
theorem sum_weighted_scores {n h : ℕ} (A : AdjMatrix n) (rows : List (ℕ × (AdjMatrix h → ℤ)))
    (positive : ∀ row ∈ rows, 0 ≤ ∑ e : Fin h ↪ Fin n, row.2 (sample A e)) :
    0 ≤ ∑ e : Fin h ↪ Fin n,
      (rows.map fun (weight, score) => (weight : ℤ) * score (sample A e)).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨weight, score⟩ := row
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum]
    exact add_nonneg
      (mul_nonneg (Int.natCast_nonneg weight) (positive (weight, score) (by simp)))
      (ih (fun r hr => positive r (List.mem_cons_of_mem _ hr)))

noncomputable def averageNumerator {h : ℕ} (f : AdjMatrix h → ℤ) (A : AdjMatrix h) : ℤ :=
  ∑ e : Fin h ↪ Fin h, f (sample A e)

theorem averageNumerator_relabel {h : ℕ} (f : AdjMatrix h → ℤ)
    (A : AdjMatrix h) (p : Fin h ≃ Fin h) :
    averageNumerator f (relabel A p) = averageNumerator f A := by
  unfold averageNumerator
  let reindex : (Fin h ↪ Fin h) ≃ (Fin h ↪ Fin h) :=
    { toFun e := e.trans p.toEmbedding
      invFun e := e.trans p.symm.toEmbedding
      left_inv e := by ext i; simp
      right_inv e := by ext i; simp }
  exact reindex.sum_comp (fun e => f (sample A e))

theorem sum_averageNumerator_nonnegative {n h : ℕ} (A : AdjMatrix n)
    (f : AdjMatrix h → ℤ) (hf : 0 ≤ ∑ e : Fin h ↪ Fin n, f (sample A e)) :
    0 ≤ ∑ e : Fin h ↪ Fin n, averageNumerator f (sample A e) := by
  unfold averageNumerator
  rw [sum_comm]
  apply sum_nonneg
  intro p _
  change 0 ≤ ∑ e : Fin h ↪ Fin n, f (relabel (sample A e) p.equivOfFiniteSelfEmbedding)
  rw [sum_sample_relabel]
  exact hf

end Erdos23Enumeration
