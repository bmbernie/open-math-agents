import IndependentCoreHeavy0015Part00

namespace IndependentCoreHeavy0015

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children006 :
    (nodeChildren 6 7 ⟨26, 0x473, 20⟩ [3, 28, 28, 35, 44]).all [[3, 28, 28, 35, 44, 52], [3, 28, 28, 35, 44, 44], [3, 28, 28, 35, 44, 28]].contains = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 2 [3, 28, 28, 35, 44] :=
  nodeCovered_branch children006 (by
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node009 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 1)

private theorem children005 :
    (nodeChildren 6 7 ⟨26, 0x473, 20⟩ [3, 28, 28, 35]).all [[3, 28, 28, 35, 44], [3, 28, 28, 35, 28]].contains = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 3 [3, 28, 28, 35] :=
  nodeCovered_branch children005 (by
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node010 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 2)

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0x473, 20⟩ [3, 28, 28]).all [[3, 28, 28, 35]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 4 [3, 28, 28] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 3)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0x473, 20⟩ [3, 28]).all [[3, 28, 28]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 5 [3, 28] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 4)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0x473, 20⟩ [3]).all [[3, 28]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 6 [3] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0x473, 20⟩ []).all [[7], [3]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ := node000

end IndependentCoreHeavy0015
