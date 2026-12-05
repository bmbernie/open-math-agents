import IndependentCoreHeavy0003Part00

namespace IndependentCoreHeavy0003

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0x844b, 20⟩ [3, 28]).all [[3, 28, 44], [3, 28, 28]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 5 [3, 28] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 4)

private theorem children001 :
    (nodeChildren 6 7 ⟨26, 0x844b, 20⟩ [3]).all [[3, 28]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 6 [3] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0x844b, 20⟩ []).all [[3]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0x844b, 20⟩ := node000

end IndependentCoreHeavy0003
