import DegreeFourStarReplay
import DeletionSampleReplay

/-! Evaluate smaller star rows by summing their scores over exterior deletions. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Finset Erdos23Enumeration Erdos23Finite

/-- A row fitting the smaller host retains its value and support in the larger host. -/
def SupportedRow.addHostVertex {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (row : SupportedRow n h context) : SupportedRow n (h + 1) context where
  order := row.order
  fits := row.fits.trans (Nat.le_succ h)
  raw := row.raw
  supported := row.supported
  nonnegative := row.nonnegative

theorem scoreRows_addHostVertex {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × SupportedRow n h context)) (B : AdjMatrix (h + 2)) :
    scoreRows (rows.map fun (w, r) => (w, r.addHostVertex)) B =
      ∑ j : Fin (h + 2), if j = 0 then 0 else scoreRows rows (sample B j.succAboveEmb) := by
  let f (A : AdjMatrix (h + 1)) := (rows.map fun (w, r) => (w : ℤ) * r.score A).sum
  let inc : Fin (h + 1) ↪ Fin (h + 2) := Fin.castSuccEmb
  have eq : (fun A : AdjMatrix (h + 2) =>
      ((rows.map fun (w,r) => (w,r.addHostVertex)).map fun (w,r) => (w : ℤ) * r.score A).sum)
      = hostLift inc f := by
    funext A
    simp only [List.map_map]
    rfl
  conv_lhs => rw [scoreRows, eq, pinnedAverage]
  have expand := sum_pinnedHostLift B 0 (Nat.le_succ h) f
  change pinnedSampleSum 0 (fun e => hostLift inc f (sample B e)) = _ at expand
  rw [expand]
  simp only [show (h + 2) - (h + 1) = 1 by omega, show h.succ - h = 1 by omega,
    Nat.descFactorial_one, Nat.cast_one, one_mul]
  exact sum_pinned_deletion_averages B f

theorem scoreRows_addHostVertex_exterior {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (rows : List (ℕ × SupportedRow n h context)) (B : AdjMatrix (h + 2)) (pivot : degree B 0 = 4) :
    scoreRows (rows.map fun (w, r) => (w, r.addHostVertex)) B =
      ∑ j : Fin (h + 2), if j ≠ 0 ∧ B 0 j = false then scoreRows rows (sample B j.succAboveEmb) else 0 := by
  rw [scoreRows_addHostVertex]
  apply sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj]
  cases adj : B 0 j with
  | false => simp [hj]
  | true =>
    have zero : j.succAboveEmb 0 = 0 := Fin.succAbove_ne_zero_zero hj
    have upper := degree_sample_le B j.succAboveEmb 0
    rw [zero, pivot] at upper
    have strict : degree (sample B j.succAboveEmb) 0 < 4 := by
      apply lt_of_le_of_ne upper
      intro degree
      have full : Erdos23Enumeration.degree (sample B j.succAboveEmb) 0 =
          Erdos23Enumeration.degree B (j.succAboveEmb 0) := by rw [zero, degree, pivot]
      obtain ⟨y, hit⟩ := neighbor_in_full_sample B j.succAboveEmb 0 full (zero.symm ▸ adj)
      exact Fin.succAbove_ne j y hit
    simp [hj, scoreRows_supported rows _ strict]

end Erdos23Catalogue.DegreeFourStarCoverage
