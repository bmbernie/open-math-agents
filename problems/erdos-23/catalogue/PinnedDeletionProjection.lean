import PinnedRootedCoverage

/-! Lift a pinned score by deleting each non-root vertex of a larger sample. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite Erdos23Catalogue.RootedEnumeration

/-- Sum the scores of the samples obtained by deleting one vertex other than zero. -/
noncomputable def pinnedDeletionScore {h : ℕ} (score : AdjMatrix (h + 1) → ℤ)
    (B : AdjMatrix (h + 2)) : ℤ :=
  ∑ j : {j : Fin (h + 2) // j ≠ 0}, score (sample B j.1.succAboveEmb)

private noncomputable def deletedEquiv {h : ℕ} (j : Fin (h + 2)) :
    Fin (h + 1) ≃ {i : Fin (h + 2) // i ≠ j} :=
  Equiv.ofBijective (fun i => ⟨j.succAbove i, Fin.succAbove_ne j i⟩)
    ⟨fun _ _ e => Fin.succAbove_right_injective (congrArg Subtype.val e), fun i => by
      obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq i.2
      exact ⟨x, Subtype.ext hx⟩⟩

private theorem deletion_relabel {h : ℕ} (score : AdjMatrix (h + 1) → ℤ)
    (invariant : ∀ B p, p 0 = 0 → score (relabel B p) = score B)
    (B : AdjMatrix (h + 2)) (p : Equiv.Perm (Fin (h + 2))) (hp : p 0 = 0)
    {j : Fin (h + 2)} (hj : j ≠ 0) :
    score (sample (relabel B p) j.succAboveEmb) = score (sample B (p j).succAboveEmb) := by
  let between := p.subtypeEquiv (p := fun i => i ≠ j) (q := fun i => i ≠ p j)
    (fun _ => p.injective.ne_iff.symm)
  let q := (deletedEquiv j).trans (between.trans (deletedEquiv (p j)).symm)
  have hq (i : Fin (h + 1)) : (p j).succAbove (q i) = p (j.succAbove i) := by
    have eq := (deletedEquiv (p j)).apply_symm_apply (between (deletedEquiv j i))
    exact congrArg Subtype.val eq
  have hj' : p j ≠ 0 := fun h => hj (p.injective (h.trans hp.symm))
  have hzero : q 0 = 0 := by
    apply (Fin.succAbove_right_injective (p := p j))
    rw [hq, Fin.succAbove_ne_zero_zero hj, Fin.succAbove_ne_zero_zero hj', hp]
  have same : sample (relabel B p) j.succAboveEmb = relabel (sample B (p j).succAboveEmb) q := by
    funext a b
    exact congrArg₂ B (hq a).symm (hq b).symm
  rw [same, invariant _ _ hzero]

theorem pinnedDeletionScore_relabel {h : ℕ} (score : AdjMatrix (h + 1) → ℤ)
    (invariant : ∀ B p, p 0 = 0 → score (relabel B p) = score B)
    (B : AdjMatrix (h + 2)) (p : Equiv.Perm (Fin (h + 2))) (hp : p 0 = 0) :
    pinnedDeletionScore score (relabel B p) = pinnedDeletionScore score B := by
  let index := p.subtypeEquiv (p := fun i => i ≠ 0) (q := fun i => i ≠ 0) (fun i =>
    ⟨fun hi h => hi (p.injective (h.trans hp.symm)), fun hi h => hi ((congrArg p h).trans hp)⟩)
  unfold pinnedDeletionScore
  rw [← index.sum_comp (fun j => score (sample B j.1.succAboveEmb))]
  exact sum_congr rfl fun j _ => deletion_relabel score invariant B p hp j.2

theorem pinnedDeletionScore_nonnegative {n h : ℕ} (A : AdjMatrix n) (pivot : Fin n)
    (score : AdjMatrix (h + 1) → ℤ)
    (nonnegative : 0 ≤ pinnedSampleSum pivot (fun e => score (sample A e))) :
    0 ≤ pinnedSampleSum pivot (fun e => pinnedDeletionScore score (sample A e)) := by
  unfold pinnedDeletionScore pinnedSampleSum
  simp_rw [ite_sum_zero, sum_comm (s := (univ : Finset (Fin (h + 2) ↪ Fin n)))]
  apply sum_nonneg
  intro j _
  let deleted : Fin (h + 1) ↪ Fin (h + 2) := j.1.succAboveEmb
  have hzero : deleted 0 = 0 := Fin.succAbove_ne_zero_zero j.2
  let f (e : Fin (h + 1) ↪ Fin n) := if e 0 = pivot then score (sample A e) else 0
  have lift := sum_restrictEmbedding deleted f
  have hs : (∑ e : Fin (h + 2) ↪ Fin n,
      if e 0 = pivot then score (sample (sample A e) deleted) else 0) =
      ∑ e : Fin (h + 2) ↪ Fin n, f (deleted.trans e) := by
    apply sum_congr rfl
    intro e _
    simp only [sample_sample, f, Function.Embedding.trans_apply, hzero]
  rw [hs, lift]
  exact mul_nonneg (Int.natCast_nonneg _) nonnegative

theorem pinnedDeletionScore_eliminates_at {n h : ℕ} {A : AdjMatrix n} (pivot : Fin n)
    (fit : h + 2 ≤ n) (hs : Symmetric A) (hl : Loopless A) (ht : TriangleFree A)
    {masks : List ℕ} (cover : CoversAt (h + 2) (by omega) 0 masks)
    (score : AdjMatrix (h + 1) → ℤ)
    (invariant : ∀ B p, p 0 = 0 → score (relabel B p) = score B)
    (nonnegative : 0 ≤ pinnedSampleSum pivot (fun e => score (sample A e)))
    (checked : ∀ word ∈ masks, pinnedDeletionScore score (matrix (h + 2) word) < 0) : False := by
  apply pinnedScore_contradiction_of_negative pivot fit (pinnedDeletionScore score) _
    (pinnedDeletionScore_nonnegative A pivot score nonnegative)
  intro e
  obtain ⟨word, hm, p, hp, hw⟩ := cover (sample A e)
    (sample_symm hs e) (sample_loopless hl e) (sample_triangleFree ht e) (by simp) 0
  rw [← pinnedDeletionScore_relabel score invariant (sample A e) p hp, hw]
  exact checked word hm

end Erdos23Enumeration
