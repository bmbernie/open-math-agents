import IndependentCoreHeavy0085Part00

namespace IndependentCoreHeavy0085

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children001 :
    (nodeChildren 6 7 ⟨27, 0x10016d, 20⟩ [7]).all [[7, 56], [7, 24]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ 6 [7] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨27, 0x10016d, 20⟩ []).all [[7], [3]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ := node000

end IndependentCoreHeavy0085
