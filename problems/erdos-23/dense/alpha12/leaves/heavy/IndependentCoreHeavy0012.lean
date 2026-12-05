import IndependentCoreHeavy0012Part00
import IndependentCoreHeavy0012Part01
import IndependentCoreHeavy0012Part02

namespace IndependentCoreHeavy0012

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children005 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [7, 56, 56, 7, 56]).all [[7, 56, 56, 7, 56, 56], [7, 56, 56, 7, 56, 25], [7, 56, 56, 7, 56, 11], [7, 56, 56, 7, 56, 7]].contains = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 2 [7, 56, 56, 7, 56] :=
  nodeCovered_branch children005 (by
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node009 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1)

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [7, 56, 56, 7]).all [[7, 56, 56, 7, 56]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 3 [7, 56, 56, 7] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 2)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [7, 56, 56]).all [[7, 56, 56, 7]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 4 [7, 56, 56] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 3)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [7, 56]).all [[7, 56, 56], [7, 56, 24]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 5 [7, 56] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    refine nodesCovered_cons node010 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 4)

private theorem children001 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [7]).all [[7, 56], [7, 24]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 6 [7] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    refine nodesCovered_cons node011 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 5)

private theorem children016 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [3, 28, 28, 35, 44]).all [[3, 28, 28, 35, 44, 60], [3, 28, 28, 35, 44, 53], [3, 28, 28, 35, 44, 52], [3, 28, 28, 35, 44, 51], [3, 28, 28, 35, 44, 49], [3, 28, 28, 35, 44, 45], [3, 28, 28, 35, 44, 44], [3, 28, 28, 35, 44, 39], [3, 28, 28, 35, 44, 37], [3, 28, 28, 35, 44, 35], [3, 28, 28, 35, 44, 29], [3, 28, 28, 35, 44, 28], [3, 28, 28, 35, 44, 23], [3, 28, 28, 35, 44, 21], [3, 28, 28, 35, 44, 19], [3, 28, 28, 35, 44, 15], [3, 28, 28, 35, 44, 13], [3, 28, 28, 35, 44, 7]].contains = true := by
  decide +kernel

theorem node016 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 2 [3, 28, 28, 35, 44] :=
  nodeCovered_branch children016 (by
    refine nodesCovered_cons node017 ?_
    refine nodesCovered_cons node018 ?_
    refine nodesCovered_cons node019 ?_
    refine nodesCovered_cons node020 ?_
    refine nodesCovered_cons node021 ?_
    refine nodesCovered_cons node022 ?_
    refine nodesCovered_cons node023 ?_
    refine nodesCovered_cons node024 ?_
    refine nodesCovered_cons node025 ?_
    refine nodesCovered_cons node026 ?_
    refine nodesCovered_cons node027 ?_
    refine nodesCovered_cons node028 ?_
    refine nodesCovered_cons node029 ?_
    refine nodesCovered_cons node030 ?_
    refine nodesCovered_cons node031 ?_
    refine nodesCovered_cons node032 ?_
    refine nodesCovered_cons node033 ?_
    refine nodesCovered_cons node034 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 1)

private theorem children015 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [3, 28, 28, 35]).all [[3, 28, 28, 35, 44], [3, 28, 28, 35, 28]].contains = true := by
  decide +kernel

theorem node015 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 3 [3, 28, 28, 35] :=
  nodeCovered_branch children015 (by
    refine nodesCovered_cons node016 ?_
    refine nodesCovered_cons node035 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 2)

private theorem children014 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [3, 28, 28]).all [[3, 28, 28, 35]].contains = true := by
  decide +kernel

theorem node014 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 4 [3, 28, 28] :=
  nodeCovered_branch children014 (by
    refine nodesCovered_cons node015 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 3)

private theorem children013 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [3, 28]).all [[3, 28, 28]].contains = true := by
  decide +kernel

theorem node013 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 5 [3, 28] :=
  nodeCovered_branch children013 (by
    refine nodesCovered_cons node014 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 4)

private theorem children012 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ [3]).all [[3, 28]].contains = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 6 [3] :=
  nodeCovered_branch children012 (by
    refine nodesCovered_cons node013 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0x73, 21⟩ []).all [[7], [3]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    refine nodesCovered_cons node012 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ := node000

end IndependentCoreHeavy0012
