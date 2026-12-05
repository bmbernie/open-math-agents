import IndependentCoreHeavy0060Part00

namespace IndependentCoreHeavy0060

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children005 :
    (nodeChildren 6 7 ⟨27, 0x16d, 21⟩ [7, 56, 7, 56, 56]).all [[7, 56, 7, 56, 56, 56], [7, 56, 7, 56, 56, 25], [7, 56, 7, 56, 56, 11], [7, 56, 7, 56, 56, 7]].contains = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 2 [7, 56, 7, 56, 56] :=
  nodeCovered_branch children005 (by
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node009 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 1)

private theorem children004 :
    (nodeChildren 6 7 ⟨27, 0x16d, 21⟩ [7, 56, 7, 56]).all [[7, 56, 7, 56, 56]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 3 [7, 56, 7, 56] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 2)

private theorem children003 :
    (nodeChildren 6 7 ⟨27, 0x16d, 21⟩ [7, 56, 7]).all [[7, 56, 7, 56]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 4 [7, 56, 7] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 3)

private theorem children002 :
    (nodeChildren 6 7 ⟨27, 0x16d, 21⟩ [7, 56]).all [[7, 56, 7]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 5 [7, 56] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 4)

private theorem children001 :
    (nodeChildren 6 7 ⟨27, 0x16d, 21⟩ [7]).all [[7, 56]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 6 [7] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨27, 0x16d, 21⟩ []).all [[7]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ := node000

end IndependentCoreHeavy0060
