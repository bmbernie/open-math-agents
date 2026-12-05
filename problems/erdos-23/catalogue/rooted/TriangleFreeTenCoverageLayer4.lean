import TriangleFreeTenCoverageLayer3
import TriangleFreeTenCoverageExtensions4x0

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered4 : Covers 4 0 masks4.maskArray.toList := by
  apply covered_of_local_extensions (n := 3) (lower := 0) (by decide) covered3
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks3.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 3 0 masks3.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks4.maskArray.toList
  have hi : i.val < 3 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  exact extensionWindow4x0 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
