import CertifiedBlockGroup

/-! Evaluate the edgeless host one rooted group at a time. -/
namespace Erdos23Enumeration

open Finset

private theorem sample_zero {h k : ℕ} (e : Fin k ↪ Fin h) :
    sample (matrix h 0) e = matrix k 0 := by
  funext i j
  simp [sample, matrix, adj]

/-- The edgeless contribution of one group of rows. -/
def RootedRowGroup.emptyAt {n h lo hi : ℕ} (g : RootedRowGroup n h lo hi) : ℤ :=
  certifiedEmptyScore (g.plainRows.map fun (w,r) => (w,r.graphRow))

/-- A root type absent from the edgeless graph contributes zero. -/
theorem RootedRowGroup.emptyAt_absent {n h lo hi : ℕ} (g : RootedRowGroup n h lo hi)
    (missing : ¬ rootMatches g.word (matrix g.rootOrder 0)) : g.emptyAt = 0 := by
  unfold RootedRowGroup.emptyAt RootedRowGroup.plainRows certifiedEmptyScore
  rw [List.map_map, List.map_map]
  change (h.descFactorial h : ℤ) *
    (g.rows.map fun (w,r) => (w : ℤ) * r.1.raw (matrix _ 0)).sum = 0
  have zeroEntries : (g.rows.map fun (w,r) => (w : ℤ) * r.1.raw (matrix _ 0)) =
      g.rows.map (fun _ => 0) := by
    apply List.map_congr_left
    rintro ⟨w,r⟩ _
    have absent : ¬ rootMatches r.1.word
        (sample (matrix (r.1.rootOrder + r.1.outerOrder) 0) (Fin.castAddEmb r.1.outerOrder)) := by
      rw [sample_zero, r.2.1, r.2.2]
      exact missing
    change (w : ℤ) * r.1.raw (matrix _ 0) = 0
    rw [r.1.zero _ absent, mul_zero]
  rw [zeroEntries]
  simp

private theorem certifiedEmptyScore_append {n h lo hi : ℕ}
    (a b : List (ℕ × GraphRow n h lo hi)) :
    certifiedEmptyScore (a ++ b) = certifiedEmptyScore a + certifiedEmptyScore b := by
  simp [certifiedEmptyScore, mul_add]

/-- Combine the edgeless contributions of all rooted groups. -/
theorem certifiedEmptyScore_grouped {n h lo hi : ℕ}
    (groups : List (RootedRowGroup n h lo hi)) :
    certifiedEmptyScore ((groups.flatMap RootedRowGroup.plainRows).map fun (w,r) => (w,r.graphRow)) =
      (groups.map RootedRowGroup.emptyAt).sum := by
  induction groups with
  | nil => simp [certifiedEmptyScore]
  | cons group tail ih =>
    simp only [List.flatMap_cons, List.map_append, certifiedEmptyScore_append, ih,
      List.map_cons, List.sum_cons, RootedRowGroup.emptyAt]

end Erdos23Enumeration
