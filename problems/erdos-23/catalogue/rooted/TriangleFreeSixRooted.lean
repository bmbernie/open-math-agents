import TriangleFreeSixRootedWindow0
import TriangleFreeSixRootedWindow1
import TriangleFreeSixRootedWindow2
import TriangleFreeSixRootedWindow3

namespace TriangleFreeSixRooted

open Erdos23Enumeration Erdos23Catalogue.RootedEnumeration

theorem covered :
    CoversAt 6 (by decide) 0 targets.toList := by
  apply coversAt_of_relabel (by decide) TriangleFreeTenCoverage.covered6
  intro word hmem root
  obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin TriangleFreeTenCoverage.masks6.maskArray.size := ⟨k, hk⟩
  have hi : i.val < 38 := by
    rw [GraphWordTable.size_maskArray] at hk
    exact hk
  by_cases h0 : i.val < 12
  · exact checked_rooted_window checked0 i ⟨by omega, h0⟩ root
  by_cases h1 : i.val < 24
  · exact checked_rooted_window checked1 i ⟨by omega, h1⟩ root
  by_cases h2 : i.val < 36
  · exact checked_rooted_window checked2 i ⟨by omega, h2⟩ root
  exact checked_rooted_window checked3 i ⟨by omega, by omega⟩ root

end TriangleFreeSixRooted

#print axioms TriangleFreeSixRooted.covered
