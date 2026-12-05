import TriangleFreeTenCoverageLayer5
import TriangleFreeTenCoverageExtensions6x0

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered6 : Covers 6 0 masks6.maskArray.toList := by
  apply covered_of_local_extensions (n := 5) (lower := 0) (by decide) covered5
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks5.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 5 0 masks5.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks6.maskArray.toList
  have hi : i.val < 14 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  exact extensionWindow6x0 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
