import PinnedSampledScore
import CompactRootReplay

/-! Enumerate pointed host orderings using only lists of the unpinned vertices. -/

namespace Erdos23Enumeration

open Finset

variable {h : ℕ}

private def pinEmbedding (e : Fin h ↪ Fin h) : Fin (h + 1) ↪ Fin (h + 1) :=
  ⟨Fin.cons 0 (Fin.succ ∘ e), by
    intro i j he
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · rfl
    · change 0 = (e j).succ at he
      exact (Fin.succ_ne_zero _ he.symm).elim
    · change (e i).succ = 0 at he
      exact (Fin.succ_ne_zero _ he).elim
    · change (e i).succ = (e j).succ at he
      exact congrArg Fin.succ (e.injective (Fin.succ_injective _ he))⟩

private theorem pinEmbedding_zero (e : Fin h ↪ Fin h) : pinEmbedding e 0 = 0 := rfl

private theorem suffix_nonzero
    (e : {e : Fin (h + 1) ↪ Fin (h + 1) // e 0 = 0}) (i : Fin h) : e.1 i.succ ≠ 0 := by
  intro hz
  exact Fin.succ_ne_zero i (e.1.injective (hz.trans e.2.symm))

private def unpinEmbedding (e : {e : Fin (h + 1) ↪ Fin (h + 1) // e 0 = 0}) :
    Fin h ↪ Fin h :=
  ⟨fun i => (e.1 i.succ).pred (suffix_nonzero e i), by
    intro i j hij
    have he : e.1 i.succ = e.1 j.succ := by
      simpa only [Fin.succ_pred] using congrArg Fin.succ hij
    exact Fin.succ_injective _ (e.1.injective he)⟩

private def pinEquiv (h : ℕ) : (Fin h ↪ Fin h) ≃ {e : Fin (h + 1) ↪ Fin (h + 1) // e 0 = 0} :=
  ⟨fun e => ⟨pinEmbedding e, pinEmbedding_zero e⟩, unpinEmbedding,
    fun e => by
      apply Function.Embedding.ext
      intro i
      change ((e i).succ).pred (Fin.succ_ne_zero (e i)) = e i
      simp,
    fun e => by
      apply Subtype.ext
      apply Function.Embedding.ext
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact e.2.symm
      · change ((e.1 i.succ).pred (suffix_nonzero e i)).succ = e.1 i.succ
        simp⟩

private def emptyMatrix (h : ℕ) : AdjMatrix h := fun _ _ => false

def pinnedHostOrders (h : ℕ) : List (List (Fin h)) :=
  compactRootLists (emptyMatrix h) h (emptyMatrix h)

private def orderVertex (order : List (Fin h)) : Fin (h + 1) → Fin (h + 1) :=
  Fin.cons 0 (fun i => ((order[i.val]?.getD i).succ))

def pointedSample (B : AdjMatrix (h + 1)) (order : List (Fin h)) : AdjMatrix (h + 1) :=
  fun i j => B (orderVertex order i) (orderVertex order j)

private theorem orderVertex_ofFn (e : Fin h ↪ Fin h) :
    orderVertex (List.ofFn e) = pinEmbedding e := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · simp [orderVertex, pinEmbedding]
    rfl

theorem pointedSample_ofFn (B : AdjMatrix (h + 1)) (e : Fin h ↪ Fin h) :
    pointedSample B (List.ofFn e) = sample B (pinEmbedding e) := by
  ext i j
  simp only [pointedSample, sample, orderVertex_ofFn]

/-- Compute the full pointed-host score by indexing only the suffix ordering. -/
def pinnedAverageExec (f : AdjMatrix (h + 1) → ℤ) (B : AdjMatrix (h + 1)) : ℤ :=
  ((pinnedHostOrders h).map fun e => f (pointedSample B e)).sum

theorem pinnedAverageExec_eq (f : AdjMatrix (h + 1) → ℤ) (B : AdjMatrix (h + 1)) :
    pinnedAverageExec f B = pinnedAverage f B := by
  classical
  let E := (Fin (h + 1) ↪ Fin (h + 1))
  let S : Finset E := univ.filter fun e => e 0 = 0
  let _ : Fintype {e : E // e 0 = 0} := Fintype.subtype S (by simp [S])
  unfold pinnedAverageExec pinnedHostOrders
  rw [sum_compactRootLists]
  simp only [pointedSample_ofFn]
  let T := {e : Fin h ↪ Fin h // Matches (emptyMatrix h) (emptyMatrix h) e}
  let _ : Fintype T := matchingFintype (emptyMatrix h) h (emptyMatrix h)
  let all : T ≃ (Fin h ↪ Fin h) :=
    ⟨Subtype.val, fun e => ⟨e, fun _ _ => rfl⟩, fun e => Subtype.ext rfl, fun _ => rfl⟩
  have step : (∑ e : T, f (sample B (pinEmbedding e.1))) =
      ∑ e : {e : E // e 0 = 0}, f (sample B e.1) := by
    apply Fintype.sum_equiv (all.trans (pinEquiv h))
    intro e
    rfl
  change (∑ e : T, f (sample B (pinEmbedding e.1))) = _
  rw [step]
  unfold pinnedAverage pinnedSampleSum
  rw [← sum_filter]
  exact (sum_subtype S (by simp [S]) fun e => f (sample B e)).symm

end Erdos23Enumeration
