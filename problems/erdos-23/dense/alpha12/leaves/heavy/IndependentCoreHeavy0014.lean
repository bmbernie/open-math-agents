import IndependentCoreHeavy0014Part00

namespace IndependentCoreHeavy0014

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children005 :
    (nodeChildren 6 7 ⟨26, 0x465, 21⟩ [3, 28, 35, 28]).all [[3, 28, 35, 28, 60], [3, 28, 35, 28, 44], [3, 28, 35, 28, 28]].contains = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 3 [3, 28, 35, 28] :=
  nodeCovered_branch children005 (by
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 2)

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0x465, 21⟩ [3, 28, 35]).all [[3, 28, 35, 28]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 4 [3, 28, 35] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 3)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0x465, 21⟩ [3, 28]).all [[3, 28, 35]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 5 [3, 28] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 4)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0x465, 21⟩ [3]).all [[3, 28]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 6 [3] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0x465, 21⟩ []).all [[7], [3]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ := node000

end IndependentCoreHeavy0014
