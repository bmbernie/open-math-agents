import PinnedRootedSum

/-! Evaluate a pinned sample sum using lists for its vertex orderings. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

private def blank (n : ℕ) : AdjMatrix n := fun _ _ => false

private def listSample {n h : ℕ} (A : AdjMatrix n) (default : Fin n)
    (vertices : List (Fin n)) : AdjMatrix (h + 1) :=
  fun i j => A (vertices[i.val]?.getD default) (vertices[j.val]?.getD default)

private theorem listSample_ofFn {n h : ℕ} (A : AdjMatrix n) (default : Fin n)
    (e : Fin (h + 1) ↪ Fin n) : listSample A default (List.ofFn e) = sample A e := by
  funext i j
  simp only [listSample, sample, List.getElem?_ofFn, dif_pos i.isLt, dif_pos j.isLt,
    Option.getD_some]

/-- Sum over ordered samples whose first vertex is the pivot. -/
def pinnedSampleCompact {n h : ℕ} (A : AdjMatrix n) (pivot : Fin n)
    (f : AdjMatrix (h + 1) → ℤ) : ℤ :=
  ((pinnedCompactRootLists (blank n) (blank (h + 1)) pivot).map
    fun e => f (listSample A pivot e)).sum

theorem pinnedSampleCompact_eq {n h : ℕ} (A : AdjMatrix n) (pivot : Fin n)
    (f : AdjMatrix (h + 1) → ℤ) :
    pinnedSampleCompact A pivot f = pinnedSampleSum pivot (fun e => f (sample A e)) := by
  classical
  unfold pinnedSampleCompact
  rw [sum_pinnedCompactRootLists]
  simp only [listSample_ofFn]
  let T := {e : Fin (h + 1) ↪ Fin n // Matches (blank n) (blank (h + 1)) e}
  let _ : Fintype T := matchingFintype (blank n) (h + 1) (blank (h + 1))
  let align : T ≃ (Fin (h + 1) ↪ Fin n) :=
    ⟨Subtype.val, fun e => ⟨e, fun _ _ => rfl⟩, fun v => Subtype.ext rfl, fun _ => rfl⟩
  exact align.sum_comp (fun e => if e 0 = pivot then f (sample A e) else 0)

/-- A direct scorer for rows with few sampled positions. -/
def pinnedCertifiedScoreCompact {n h lo hi delta : ℕ}
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta)) (B : AdjMatrix (h + 1)) : ℤ :=
  (rows.map fun (w, row) => (w : ℤ) * ((h - row.order).descFactorial (h - row.order) : ℤ) *
    pinnedSampleCompact B 0 row.raw).sum

theorem pinnedCertifiedScoreCompact_eq {n h lo hi delta : ℕ}
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta)) (B : AdjMatrix (h + 1)) :
    pinnedCertifiedScoreCompact rows B = pinnedCertifiedScore rows B := by
  rw [← pinnedCertifiedScoreExec_eq]
  simp only [pinnedCertifiedScoreCompact, pinnedCertifiedScoreExec, pinnedSampleCompact_eq,
    pinnedSumSamples_eq]

end Erdos23Enumeration
