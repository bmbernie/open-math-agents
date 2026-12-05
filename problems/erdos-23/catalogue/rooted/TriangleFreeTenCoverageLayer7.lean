import TriangleFreeTenCoverageLayer6
import TriangleFreeTenCoverageExtensions7x0
import TriangleFreeTenCoverageExtensions7x1

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered7 : Covers 7 0 masks7.maskArray.toList := by
  apply covered_of_local_extensions (n := 6) (lower := 0) (by decide) covered6
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks6.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 6 0 masks6.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks7.maskArray.toList
  have hi : i.val < 38 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  by_cases h1 : i.val < 20
  · exact extensionWindow7x0 i ⟨by omega, by omega⟩
  · exact extensionWindow7x1 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
