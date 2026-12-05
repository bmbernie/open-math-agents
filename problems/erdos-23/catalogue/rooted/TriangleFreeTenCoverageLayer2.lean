import TriangleFreeTenCoverageStart
import TriangleFreeTenCoverageExtensions2x0

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered2 : Covers 2 0 masks2.maskArray.toList := by
  apply covered_of_local_extensions (n := 1) (lower := 0) (by decide) covered1
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks1.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 1 0 masks1.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks2.maskArray.toList
  have hi : i.val < 1 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  exact extensionWindow2x0 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
