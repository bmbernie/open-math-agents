import IndependentCoreHeavy0006Part00

namespace IndependentCoreHeavy0006

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children005 :
    (nodeChildren 6 7 ⟨26, 0x8b, 22⟩ [7, 56, 56, 56, 7]).all [[7, 56, 56, 56, 7, 57], [7, 56, 56, 56, 7, 56], [7, 56, 56, 56, 7, 27], [7, 56, 56, 56, 7, 25], [7, 56, 56, 56, 7, 15], [7, 56, 56, 56, 7, 11], [7, 56, 56, 56, 7, 7]].contains = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 2 [7, 56, 56, 56, 7] :=
  nodeCovered_branch children005 (by
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node009 ?_
    refine nodesCovered_cons node010 ?_
    refine nodesCovered_cons node011 ?_
    refine nodesCovered_cons node012 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 1)

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0x8b, 22⟩ [7, 56, 56, 56]).all [[7, 56, 56, 56, 7]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 3 [7, 56, 56, 56] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 2)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0x8b, 22⟩ [7, 56, 56]).all [[7, 56, 56, 56]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 4 [7, 56, 56] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 3)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0x8b, 22⟩ [7, 56]).all [[7, 56, 56]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 5 [7, 56] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 4)

private theorem children001 :
    (nodeChildren 6 7 ⟨26, 0x8b, 22⟩ [7]).all [[7, 56]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 6 [7] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0x8b, 22⟩ []).all [[7]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8b, 22⟩ := node000

end IndependentCoreHeavy0006
