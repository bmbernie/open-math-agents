import TriangleFreeSevenRootedWindow0
import TriangleFreeSevenRootedWindow1
import TriangleFreeSevenRootedWindow2
import TriangleFreeSevenRootedWindow3
import TriangleFreeSevenRootedWindow4
import TriangleFreeSevenRootedWindow5
import TriangleFreeSevenRootedWindow6
import TriangleFreeSevenRootedWindow7
import TriangleFreeSevenRootedWindow8

namespace TriangleFreeSevenRooted

open Erdos23Enumeration Erdos23Catalogue.RootedEnumeration

theorem covered :
    CoversAt 7 (by decide) 0 targets.toList := by
  apply coversAt_of_relabel (by decide) TriangleFreeTenCoverage.covered7
  intro word hmem root
  obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.1 hmem)
  let i : Fin TriangleFreeTenCoverage.masks7.maskArray.size := ⟨k, hk⟩
  have hi : i.val < 107 := by
    rw [GraphWordTable.size_maskArray] at hk
    exact hk
  by_cases h0 : i.val < 12
  · exact checked_rooted_window checked0 i ⟨by omega, h0⟩ root
  by_cases h1 : i.val < 24
  · exact checked_rooted_window checked1 i ⟨by omega, h1⟩ root
  by_cases h2 : i.val < 36
  · exact checked_rooted_window checked2 i ⟨by omega, h2⟩ root
  by_cases h3 : i.val < 48
  · exact checked_rooted_window checked3 i ⟨by omega, h3⟩ root
  by_cases h4 : i.val < 60
  · exact checked_rooted_window checked4 i ⟨by omega, h4⟩ root
  by_cases h5 : i.val < 72
  · exact checked_rooted_window checked5 i ⟨by omega, h5⟩ root
  by_cases h6 : i.val < 84
  · exact checked_rooted_window checked6 i ⟨by omega, h6⟩ root
  by_cases h7 : i.val < 96
  · exact checked_rooted_window checked7 i ⟨by omega, h7⟩ root
  exact checked_rooted_window checked8 i ⟨by omega, by omega⟩ root

end TriangleFreeSevenRooted

#print axioms TriangleFreeSevenRooted.covered
