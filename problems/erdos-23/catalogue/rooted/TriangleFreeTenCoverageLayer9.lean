import TriangleFreeTenCoverageLayer8
import TriangleFreeTenCoverageExtensions9x0
import TriangleFreeTenCoverageExtensions9x1
import TriangleFreeTenCoverageExtensions9x2
import TriangleFreeTenCoverageExtensions9x3
import TriangleFreeTenCoverageExtensions9x4
import TriangleFreeTenCoverageExtensions9x5
import TriangleFreeTenCoverageExtensions9x6
import TriangleFreeTenCoverageExtensions9x7
import TriangleFreeTenCoverageExtensions9x8
import TriangleFreeTenCoverageExtensions9x9
import TriangleFreeTenCoverageExtensions9x10
import TriangleFreeTenCoverageExtensions9x11
import TriangleFreeTenCoverageExtensions9x12
import TriangleFreeTenCoverageExtensions9x13
import TriangleFreeTenCoverageExtensions9x14
import TriangleFreeTenCoverageExtensions9x15
import TriangleFreeTenCoverageExtensions9x16
import TriangleFreeTenCoverageExtensions9x17
import TriangleFreeTenCoverageExtensions9x18
import TriangleFreeTenCoverageExtensions9x19
import TriangleFreeTenCoverageExtensions9x20
import TriangleFreeTenCoverageExtensions9x21
import TriangleFreeTenCoverageExtensions9x22
import TriangleFreeTenCoverageExtensions9x23

namespace TriangleFreeTenCoverage
open Erdos23Enumeration Erdos23Catalogue.LocalReplay

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem covered9 : Covers 9 0 masks9.maskArray.toList := by
  apply covered_of_local_extensions (n := 8) (lower := 0) (by decide) covered8
  intro word hmem
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin masks8.maskArray.size := ⟨j, hj⟩
  change ∃ (targets : Array ℕ) (witnesses : ℕ × ℕ),
    checkLocalExtensions 8 0 masks8.maskArray[i.val] targets witnesses = true ∧
      targets.toList ⊆ masks9.maskArray.toList
  have hi : i.val < 410 := by
    rw [GraphWordTable.size_maskArray] at hj
    exact hj
  by_cases h12 : i.val < 234
  · by_cases h6 : i.val < 120
    · by_cases h3 : i.val < 60
      · by_cases h1 : i.val < 20
        · exact extensionWindow9x0 i ⟨by omega, by omega⟩
        · by_cases h2 : i.val < 40
          · exact extensionWindow9x1 i ⟨by omega, by omega⟩
          · exact extensionWindow9x2 i ⟨by omega, by omega⟩
      · by_cases h4 : i.val < 80
        · exact extensionWindow9x3 i ⟨by omega, by omega⟩
        · by_cases h5 : i.val < 100
          · exact extensionWindow9x4 i ⟨by omega, by omega⟩
          · exact extensionWindow9x5 i ⟨by omega, by omega⟩
    · by_cases h9 : i.val < 180
      · by_cases h7 : i.val < 140
        · exact extensionWindow9x6 i ⟨by omega, by omega⟩
        · by_cases h8 : i.val < 160
          · exact extensionWindow9x7 i ⟨by omega, by omega⟩
          · exact extensionWindow9x8 i ⟨by omega, by omega⟩
      · by_cases h10 : i.val < 200
        · exact extensionWindow9x9 i ⟨by omega, by omega⟩
        · by_cases h11 : i.val < 214
          · exact extensionWindow9x10 i ⟨by omega, by omega⟩
          · exact extensionWindow9x11 i ⟨by omega, by omega⟩
  · by_cases h18 : i.val < 343
    · by_cases h15 : i.val < 294
      · by_cases h13 : i.val < 254
        · exact extensionWindow9x12 i ⟨by omega, by omega⟩
        · by_cases h14 : i.val < 274
          · exact extensionWindow9x13 i ⟨by omega, by omega⟩
          · exact extensionWindow9x14 i ⟨by omega, by omega⟩
      · by_cases h16 : i.val < 314
        · exact extensionWindow9x15 i ⟨by omega, by omega⟩
        · by_cases h17 : i.val < 330
          · exact extensionWindow9x16 i ⟨by omega, by omega⟩
          · exact extensionWindow9x17 i ⟨by omega, by omega⟩
    · by_cases h21 : i.val < 381
      · by_cases h19 : i.val < 357
        · exact extensionWindow9x18 i ⟨by omega, by omega⟩
        · by_cases h20 : i.val < 370
          · exact extensionWindow9x19 i ⟨by omega, by omega⟩
          · exact extensionWindow9x20 i ⟨by omega, by omega⟩
      · by_cases h22 : i.val < 391
        · exact extensionWindow9x21 i ⟨by omega, by omega⟩
        · by_cases h23 : i.val < 403
          · exact extensionWindow9x22 i ⟨by omega, by omega⟩
          · exact extensionWindow9x23 i ⟨by omega, by omega⟩

end TriangleFreeTenCoverage
