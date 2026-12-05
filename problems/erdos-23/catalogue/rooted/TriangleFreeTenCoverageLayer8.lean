import TriangleFreeTenCoverageLayer7
import TriangleFreeTenCoverageExtensions8x0
import TriangleFreeTenCoverageExtensions8x1
import TriangleFreeTenCoverageExtensions8x2
import TriangleFreeTenCoverageExtensions8x3
import TriangleFreeTenCoverageExtensions8x4
import TriangleFreeTenCoverageExtensions8x5

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered8 : Covers 8 0 masks8.maskArray.toList := by
  apply covered_of_local_extensions (n := 7) (lower := 0) (by decide) covered7
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks7.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 7 0 masks7.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks8.maskArray.toList
  have hi : i.val < 107 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  by_cases h3 : i.val < 60
  · by_cases h1 : i.val < 20
    · exact extensionWindow8x0 i ⟨by omega, by omega⟩
    · by_cases h2 : i.val < 40
      · exact extensionWindow8x1 i ⟨by omega, by omega⟩
      · exact extensionWindow8x2 i ⟨by omega, by omega⟩
  · by_cases h4 : i.val < 80
    · exact extensionWindow8x3 i ⟨by omega, by omega⟩
    · by_cases h5 : i.val < 99
      · exact extensionWindow8x4 i ⟨by omega, by omega⟩
      · exact extensionWindow8x5 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
