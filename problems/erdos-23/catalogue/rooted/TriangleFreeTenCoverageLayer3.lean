import TriangleFreeTenCoverageLayer2
import TriangleFreeTenCoverageExtensions3x0

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered3 : Covers 3 0 masks3.maskArray.toList := by
  apply covered_of_local_extensions (n := 2) (lower := 0) (by decide) covered2
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks2.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 2 0 masks2.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks3.maskArray.toList
  have hi : i.val < 2 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  exact extensionWindow3x0 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
