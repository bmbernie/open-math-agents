import IndependentCoreHeavy0000Part00
import IndependentCoreHeavy0000Part01
import IndependentCoreHeavy0000Part02
import IndependentCoreHeavy0000Part03

namespace IndependentCoreHeavy0000

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children009 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7, 56, 56, 56, 27]).all [[7, 56, 56, 56, 27, 45], [7, 56, 56, 56, 27, 44], [7, 56, 56, 56, 27, 39], [7, 56, 56, 56, 27, 37], [7, 56, 56, 56, 27, 35], [7, 56, 56, 56, 27, 15], [7, 56, 56, 56, 27, 13], [7, 56, 56, 56, 27, 7]].contains = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 27] :=
  nodeCovered_branch children009 (by
    refine nodesCovered_cons node010 ?_
    refine nodesCovered_cons node011 ?_
    refine nodesCovered_cons node012 ?_
    refine nodesCovered_cons node013 ?_
    refine nodesCovered_cons node014 ?_
    refine nodesCovered_cons node015 ?_
    refine nodesCovered_cons node016 ?_
    refine nodesCovered_cons node017 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1)

private theorem children018 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7, 56, 56, 56, 25]).all [[7, 56, 56, 56, 25, 46], [7, 56, 56, 56, 25, 39], [7, 56, 56, 56, 25, 38], [7, 56, 56, 56, 25, 15], [7, 56, 56, 56, 25, 7]].contains = true := by
  decide +kernel

theorem node018 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 25] :=
  nodeCovered_branch children018 (by
    refine nodesCovered_cons node019 ?_
    refine nodesCovered_cons node020 ?_
    refine nodesCovered_cons node021 ?_
    refine nodesCovered_cons node022 ?_
    refine nodesCovered_cons node023 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1)

private theorem children024 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7, 56, 56, 56, 15]).all [[7, 56, 56, 56, 15, 57], [7, 56, 56, 56, 15, 56], [7, 56, 56, 56, 15, 51], [7, 56, 56, 56, 15, 49], [7, 56, 56, 56, 15, 27], [7, 56, 56, 56, 15, 25], [7, 56, 56, 56, 15, 23], [7, 56, 56, 56, 15, 19], [7, 56, 56, 56, 15, 15], [7, 56, 56, 56, 15, 11], [7, 56, 56, 56, 15, 7]].contains = true := by
  decide +kernel

theorem node024 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 15] :=
  nodeCovered_branch children024 (by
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
    refine nodesCovered_cons node035 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1)

private theorem children036 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7, 56, 56, 56, 11]).all [[7, 56, 56, 56, 11, 60], [7, 56, 56, 56, 11, 55], [7, 56, 56, 56, 11, 53], [7, 56, 56, 56, 11, 52], [7, 56, 56, 56, 11, 51], [7, 56, 56, 56, 11, 29], [7, 56, 56, 56, 11, 23], [7, 56, 56, 56, 11, 21], [7, 56, 56, 56, 11, 15], [7, 56, 56, 56, 11, 7]].contains = true := by
  decide +kernel

theorem node036 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 11] :=
  nodeCovered_branch children036 (by
    refine nodesCovered_cons node037 ?_
    refine nodesCovered_cons node038 ?_
    refine nodesCovered_cons node039 ?_
    refine nodesCovered_cons node040 ?_
    refine nodesCovered_cons node041 ?_
    refine nodesCovered_cons node042 ?_
    refine nodesCovered_cons node043 ?_
    refine nodesCovered_cons node044 ?_
    refine nodesCovered_cons node045 ?_
    refine nodesCovered_cons node046 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1)

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7, 56, 56, 56]).all [[7, 56, 56, 56, 59], [7, 56, 56, 56, 57], [7, 56, 56, 56, 56], [7, 56, 56, 56, 31], [7, 56, 56, 56, 27], [7, 56, 56, 56, 25], [7, 56, 56, 56, 15], [7, 56, 56, 56, 11], [7, 56, 56, 56, 7]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 3 [7, 56, 56, 56] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node009 ?_
    refine nodesCovered_cons node018 ?_
    refine nodesCovered_cons node024 ?_
    refine nodesCovered_cons node036 ?_
    refine nodesCovered_cons node047 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7, 56, 56]).all [[7, 56, 56, 56]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 4 [7, 56, 56] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 3)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7, 56]).all [[7, 56, 56]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 5 [7, 56] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 4)

private theorem children001 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ [7]).all [[7, 56]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 6 [7] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0xb, 23⟩ []).all [[7]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ := node000

end IndependentCoreHeavy0000
