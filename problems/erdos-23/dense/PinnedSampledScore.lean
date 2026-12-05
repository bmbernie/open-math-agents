import CertifiedGraphRows

/-! Finite sampling with a fixed image for the distinguished vertex. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite
open scoped BigOperators

/-- Sum over injective samples with first vertex mapped to `pivot`. -/
noncomputable def pinnedSampleSum {n h : ℕ} (pivot : Fin n) (f : (Fin (h + 1) ↪ Fin n) → ℤ) : ℤ :=
  ∑ e : Fin (h + 1) ↪ Fin n, if e 0 = pivot then f e else 0

theorem sum_pinnedHostLift {n h s : ℕ} (A : AdjMatrix n) (pivot : Fin n)
    (fit : s ≤ h) (f : AdjMatrix (s + 1) → ℤ) :
    pinnedSampleSum pivot (fun e : Fin (h + 1) ↪ Fin n =>
      hostLift (Fin.castLEEmb (Nat.succ_le_succ fit)) f (sample A e)) =
      ((n - (s + 1)).descFactorial (h - s) : ℤ) * pinnedSampleSum pivot (fun e => f (sample A e)) := by
  let positions : Fin (s + 1) ↪ Fin (h + 1) := Fin.castLEEmb (Nat.succ_le_succ fit)
  let score (e : Fin (s + 1) ↪ Fin n) := if e 0 = pivot then f (sample A e) else 0
  have lift := sum_restrictEmbedding positions score
  simp only [Fintype.card_fin] at lift
  rw [show (h + 1) - (s + 1) = h - s by omega] at lift
  exact lift

/-- Sum a score over every ordering of a host that fixes its distinguished vertex. -/
noncomputable def pinnedAverage {h : ℕ} (f : AdjMatrix (h + 1) → ℤ) (A : AdjMatrix (h + 1)) : ℤ :=
  pinnedSampleSum 0 fun e => f (sample A e)

theorem pinnedAverage_relabel {h : ℕ} (f : AdjMatrix (h + 1) → ℤ) (A : AdjMatrix (h + 1))
    (p : Equiv.Perm (Fin (h + 1))) (hp : p 0 = 0) :
    pinnedAverage f (relabel A p) = pinnedAverage f A := by
  let reindex : (Fin (h + 1) ↪ Fin (h + 1)) ≃ (Fin (h + 1) ↪ Fin (h + 1)) :=
    { toFun e := e.trans p.toEmbedding
      invFun e := e.trans p.symm.toEmbedding
      left_inv e := by ext i; simp
      right_inv e := by ext i; simp }
  let g (e : Fin (h + 1) ↪ Fin (h + 1)) := if e 0 = 0 then f (sample A e) else 0
  have hg (e : Fin (h + 1) ↪ Fin (h + 1)) :
      (if e 0 = 0 then f (sample (relabel A p) e) else 0) = g (reindex e) := by
    have he : p (e 0) = 0 ↔ e 0 = 0 :=
      ⟨fun h => p.injective (h.trans hp.symm), fun h => (congrArg p h).trans hp⟩
    have hs : sample (relabel A p) e = sample A (reindex e) := rfl
    simp only [hs, he, g, reindex, Equiv.coe_fn_mk, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
  unfold pinnedAverage pinnedSampleSum
  simp_rw [hg]
  exact reindex.sum_comp g

/-- Put the distinguished vertex first, and retain the order of the rest. -/
def pointFirst {h : ℕ} (j : Fin (h + 1)) : Equiv.Perm (Fin (h + 1)) :=
  (finSuccEquiv h).trans (finSuccEquiv' j).symm

@[simp] theorem pointFirst_zero {h : ℕ} (j : Fin (h + 1)) : pointFirst j 0 = j := by
  simp [pointFirst]

@[simp] theorem pointFirst_succ {h : ℕ} (j : Fin (h + 1)) (i : Fin h) :
    pointFirst j i.succ = j.succAbove i := by
  simp [pointFirst]

theorem pinnedAverage_pointFirst {h : ℕ} (f : AdjMatrix (h + 1) → ℤ)
    (A : AdjMatrix (h + 1)) (j : Fin (h + 1)) :
    pinnedAverage f (relabel A (pointFirst j)) =
      pinnedAverage f (relabel A (Equiv.swap 0 j)) := by
  let p := (Equiv.swap 0 j).trans (pointFirst j).symm
  have hp : p 0 = 0 := by
    change (pointFirst j).symm ((Equiv.swap 0 j) 0) = 0
    rw [Equiv.swap_apply_left]
    apply (pointFirst j).injective
    rw [Equiv.apply_symm_apply, pointFirst_zero]
  have relation : relabel (relabel A (pointFirst j)) p = relabel A (Equiv.swap 0 j) := by
    funext i l
    simp [relabel, p]
  rw [← pinnedAverage_relabel f (relabel A (pointFirst j)) p hp, relation]

theorem pinnedSampleSum_relabel {n h : ℕ} (A : AdjMatrix n) (pivot : Fin n)
    (f : AdjMatrix (h + 1) → ℤ) (p : Equiv.Perm (Fin (h + 1))) (hp : p 0 = 0) :
    pinnedSampleSum pivot (fun e : Fin (h + 1) ↪ Fin n => f (relabel (sample A e) p)) =
      pinnedSampleSum pivot (fun e => f (sample A e)) := by
  let reindex : (Fin (h + 1) ↪ Fin n) ≃ (Fin (h + 1) ↪ Fin n) :=
    { toFun e := p.toEmbedding.trans e
      invFun e := p.symm.toEmbedding.trans e
      left_inv e := by ext i; simp
      right_inv e := by ext i; simp }
  let g (e : Fin (h + 1) ↪ Fin n) := if e 0 = pivot then f (sample A e) else 0
  have hg (e : Fin (h + 1) ↪ Fin n) :
      (if e 0 = pivot then f (relabel (sample A e) p) else 0) = g (reindex e) := by
    change (if e 0 = pivot then f _ else 0) = if e (p 0) = pivot then f _ else 0
    rw [hp]
    rfl
  unfold pinnedSampleSum
  simp_rw [hg]
  exact reindex.sum_comp g

theorem pinnedAverage_nonnegative {n h : ℕ} (A : AdjMatrix n) (pivot : Fin n)
    (f : AdjMatrix (h + 1) → ℤ)
    (hf : 0 ≤ pinnedSampleSum pivot (fun e => f (sample A e))) :
    0 ≤ pinnedSampleSum pivot (fun e => pinnedAverage f (sample A e)) := by
  unfold pinnedAverage pinnedSampleSum
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_nonneg
  intro p _
  by_cases hp : p 0 = 0
  · simp only [hp, if_true]
    let permutation := p.equivOfFiniteSelfEmbedding
    change 0 ≤ pinnedSampleSum pivot (fun e => f (relabel (sample A e) permutation))
    rwa [pinnedSampleSum_relabel A pivot f permutation hp]
  · simp [hp]

theorem pinnedScore_contradiction_of_negative {n h : ℕ} {A : AdjMatrix n} (pivot : Fin n)
    (fit : h + 1 ≤ n) (score : AdjMatrix (h + 1) → ℤ)
    (hneg : ∀ e : Fin (h + 1) ↪ Fin n, score (sample A e) < 0)
    (nonnegative : 0 ≤ pinnedSampleSum pivot (fun e => score (sample A e))) : False := by
  let z : Fin n := ⟨0, by omega⟩
  let e₀ : Fin (h + 1) ↪ Fin n := (Fin.castLEEmb fit).trans (Equiv.swap z pivot).toEmbedding
  have h₀ : e₀ 0 = pivot := by
    change Equiv.swap z pivot z = pivot
    simp
  have hsum : pinnedSampleSum pivot (fun e => score (sample A e)) < 0 := by
    unfold pinnedSampleSum
    apply sum_neg'
    · intro e _
      split
      · exact (hneg e).le
      · exact le_rfl
    · refine ⟨e₀, mem_univ _, ?_⟩
      rw [if_pos h₀]
      exact hneg e₀
  exact hsum.not_ge nonnegative

theorem pinnedScore_contradiction {n h : ℕ} {A : AdjMatrix n} (pivot : Fin n)
    (fit : h + 1 ≤ n) (hs : Symmetric A) (hl : Loopless A) (ht : TriangleFree A)
    {masks : List ℕ} (covered : Covers (h + 1) 0 masks) (score : AdjMatrix (h + 1) → ℤ)
    (invariant : ∀ B p, p 0 = 0 → score (relabel B p) = score B)
    (checked : ∀ word ∈ masks, ∀ j : Fin (h + 1),
      score (relabel (matrix (h + 1) word) (Equiv.swap 0 j)) < 0)
    (nonnegative : 0 ≤ pinnedSampleSum pivot (fun e => score (sample A e))) : False := by
  have hneg (e : Fin (h + 1) ↪ Fin n) : score (sample A e) < 0 := by
    obtain ⟨word, hw, _, p, hword⟩ := covered (sample A e)
      (sample_symm hs e) (sample_loopless hl e) (sample_triangleFree ht e) (by simp)
    let j := p.symm 0
    let q := (Equiv.swap 0 j).trans p
    have hq : q 0 = 0 := by simp [q, j]
    have relation : relabel (sample A e) q = relabel (relabel (sample A e) p) (Equiv.swap 0 j) := rfl
    rw [← invariant (sample A e) q hq, relation, hword]
    exact checked word hw j
  exact pinnedScore_contradiction_of_negative pivot fit score hneg nonnegative

end Erdos23Enumeration
