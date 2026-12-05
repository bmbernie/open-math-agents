import IndependentCoreHeavy0009Part00
import IndependentCoreHeavy0009Part01
import IndependentCoreHeavy0009Part02
import IndependentCoreHeavy0009Part03

namespace IndependentCoreHeavy0009

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3, 60, 28]).all [[3, 60, 28, 44], [3, 60, 28, 28]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 4 [3, 60, 28] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    refine nodesCovered_cons node006 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3, 60]).all [[3, 60, 28]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 5 [3, 60] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 4)

private theorem children008 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3, 28, 60]).all [[3, 28, 60, 44], [3, 28, 60, 28]].contains = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 4 [3, 28, 60] :=
  nodeCovered_branch children008 (by
    refine nodesCovered_cons node009 ?_
    refine nodesCovered_cons node010 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3)

private theorem children013 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3, 28, 44, 52]).all [[3, 28, 44, 52, 60], [3, 28, 44, 52, 56], [3, 28, 44, 52, 52], [3, 28, 44, 52, 44], [3, 28, 44, 52, 28]].contains = true := by
  decide +kernel

theorem node013 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3 [3, 28, 44, 52] :=
  nodeCovered_branch children013 (by
    refine nodesCovered_cons node014 ?_
    refine nodesCovered_cons node015 ?_
    refine nodesCovered_cons node016 ?_
    refine nodesCovered_cons node017 ?_
    refine nodesCovered_cons node018 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 2)

private theorem children011 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3, 28, 44]).all [[3, 28, 44, 60], [3, 28, 44, 52], [3, 28, 44, 44], [3, 28, 44, 28]].contains = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 4 [3, 28, 44] :=
  nodeCovered_branch children011 (by
    refine nodesCovered_cons node012 ?_
    refine nodesCovered_cons node013 ?_
    refine nodesCovered_cons node019 ?_
    refine nodesCovered_cons node020 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3)

private theorem children021 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3, 28, 28]).all [[3, 28, 28, 60], [3, 28, 28, 44], [3, 28, 28, 28]].contains = true := by
  decide +kernel

theorem node021 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 4 [3, 28, 28] :=
  nodeCovered_branch children021 (by
    refine nodesCovered_cons node022 ?_
    refine nodesCovered_cons node023 ?_
    refine nodesCovered_cons node024 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 3)

private theorem children007 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3, 28]).all [[3, 28, 60], [3, 28, 44], [3, 28, 28]].contains = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 5 [3, 28] :=
  nodeCovered_branch children007 (by
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node011 ?_
    refine nodesCovered_cons node021 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 4)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ [3]).all [[3, 60], [3, 28]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 6 [3] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    refine nodesCovered_cons node007 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0x10004b, 21⟩ []).all [[7], [3]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0x10004b, 21⟩ := node000

end IndependentCoreHeavy0009
