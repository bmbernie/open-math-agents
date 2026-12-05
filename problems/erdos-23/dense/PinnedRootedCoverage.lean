import PinnedGraphRows
import RootedEnumeration

/-! Apply a pinned certificate to a census of graphs with a distinguished vertex. -/

namespace Erdos23Enumeration

open Erdos23Catalogue.RootedEnumeration

theorem pinnedCertificate_eliminates_at {n h lo hi delta : ℕ} {A : AdjMatrix n}
    (pivot : Fin n) (fit : h + 1 ≤ n) (bad : CutObstruction n lo hi A) (hd : degree A pivot = delta)
    {masks : List ℕ} (cover : CoversAt (h + 1) (Nat.succ_pos _) 0 masks)
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta))
    (checked : ∀ word ∈ masks, pinnedCertifiedScore rows (matrix (h + 1) word) < 0) : False := by
  refine pinnedScore_contradiction_of_negative pivot fit (pinnedCertifiedScore rows) ?_
    (pinnedCertifiedScore_nonneg pivot fit bad hd rows)
  intro sampleEmbedding
  let B := sample A sampleEmbedding
  obtain ⟨word, hw, p, hp, hword⟩ := cover B
    (sample_symm bad.symmetric sampleEmbedding) (sample_loopless bad.loopless sampleEmbedding)
    (sample_triangleFree bad.triangleFree sampleEmbedding) (by simp) 0
  have hfixed : p 0 = 0 := hp
  have hrelabel : pinnedCertifiedScore rows (relabel B p) = pinnedCertifiedScore rows B :=
    pinnedAverage_relabel _ B p hfixed
  rw [← hrelabel, hword]
  exact checked word hw

end Erdos23Enumeration
