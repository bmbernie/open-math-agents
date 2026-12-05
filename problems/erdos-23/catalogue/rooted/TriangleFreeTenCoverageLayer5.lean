import TriangleFreeTenCoverageLayer4
import TriangleFreeTenCoverageExtensions5x0

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered5 : Covers 5 0 masks5.maskArray.toList := by
  apply covered_of_local_extensions (n := 4) (lower := 0) (by decide) covered4
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks4.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 4 0 masks4.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks5.maskArray.toList
  have hi : i.val < 7 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  exact extensionWindow5x0 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
