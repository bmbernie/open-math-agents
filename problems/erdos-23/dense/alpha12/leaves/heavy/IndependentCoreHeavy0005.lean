import IndependentCoreHeavy0005Part00
import IndependentCoreHeavy0005Part01
import IndependentCoreHeavy0005Part02
import IndependentCoreHeavy0005Part03
import IndependentCoreHeavy0005Part04
import IndependentCoreHeavy0005Part05
import IndependentCoreHeavy0005Part06

namespace IndependentCoreHeavy0005

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children005 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 56, 7]).all [[7, 56, 56, 56, 7, 59], [7, 56, 56, 56, 7, 57], [7, 56, 56, 56, 7, 56], [7, 56, 56, 56, 7, 31], [7, 56, 56, 56, 7, 27], [7, 56, 56, 56, 7, 25], [7, 56, 56, 56, 7, 15], [7, 56, 56, 56, 7, 11], [7, 56, 56, 56, 7, 7]].contains = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2 [7, 56, 56, 56, 7] :=
  nodeCovered_branch children005 (by
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node009 ?_
    refine nodesCovered_cons node010 ?_
    refine nodesCovered_cons node011 ?_
    refine nodesCovered_cons node012 ?_
    refine nodesCovered_cons node013 ?_
    refine nodesCovered_cons node014 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1)

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 56]).all [[7, 56, 56, 56, 7]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 3 [7, 56, 56, 56] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2)

private theorem children016 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 25, 38]).all [[7, 56, 56, 25, 38, 62], [7, 56, 56, 25, 38, 59], [7, 56, 56, 25, 38, 58], [7, 56, 56, 25, 38, 57], [7, 56, 56, 25, 38, 56], [7, 56, 56, 25, 38, 47], [7, 56, 56, 25, 38, 46], [7, 56, 56, 25, 38, 43], [7, 56, 56, 25, 38, 42], [7, 56, 56, 25, 38, 41], [7, 56, 56, 25, 38, 39], [7, 56, 56, 25, 38, 38], [7, 56, 56, 25, 38, 35], [7, 56, 56, 25, 38, 31], [7, 56, 56, 25, 38, 30], [7, 56, 56, 25, 38, 27], [7, 56, 56, 25, 38, 26], [7, 56, 56, 25, 38, 25], [7, 56, 56, 25, 38, 15], [7, 56, 56, 25, 38, 14], [7, 56, 56, 25, 38, 11], [7, 56, 56, 25, 38, 7]].contains = true := by
  decide +kernel

theorem node016 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2 [7, 56, 56, 25, 38] :=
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
    refine nodesCovered_cons node035 ?_
    refine nodesCovered_cons node036 ?_
    refine nodesCovered_cons node037 ?_
    refine nodesCovered_cons node038 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1)

private theorem children015 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 25]).all [[7, 56, 56, 25, 38]].contains = true := by
  decide +kernel

theorem node015 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 3 [7, 56, 56, 25] :=
  nodeCovered_branch children015 (by
    refine nodesCovered_cons node016 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2)

private theorem children040 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 11, 52]).all [[7, 56, 56, 11, 52, 61], [7, 56, 56, 11, 52, 60], [7, 56, 56, 11, 52, 59], [7, 56, 56, 11, 52, 57], [7, 56, 56, 11, 52, 56], [7, 56, 56, 11, 52, 55], [7, 56, 56, 11, 52, 53], [7, 56, 56, 11, 52, 52], [7, 56, 56, 11, 52, 51], [7, 56, 56, 11, 52, 49], [7, 56, 56, 11, 52, 31], [7, 56, 56, 11, 52, 29], [7, 56, 56, 11, 52, 28], [7, 56, 56, 11, 52, 27], [7, 56, 56, 11, 52, 25], [7, 56, 56, 11, 52, 23], [7, 56, 56, 11, 52, 21], [7, 56, 56, 11, 52, 19], [7, 56, 56, 11, 52, 15], [7, 56, 56, 11, 52, 13], [7, 56, 56, 11, 52, 11], [7, 56, 56, 11, 52, 7]].contains = true := by
  decide +kernel

theorem node040 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2 [7, 56, 56, 11, 52] :=
  nodeCovered_branch children040 (by
    refine nodesCovered_cons node041 ?_
    refine nodesCovered_cons node042 ?_
    refine nodesCovered_cons node043 ?_
    refine nodesCovered_cons node044 ?_
    refine nodesCovered_cons node045 ?_
    refine nodesCovered_cons node046 ?_
    refine nodesCovered_cons node047 ?_
    refine nodesCovered_cons node048 ?_
    refine nodesCovered_cons node049 ?_
    refine nodesCovered_cons node050 ?_
    refine nodesCovered_cons node051 ?_
    refine nodesCovered_cons node052 ?_
    refine nodesCovered_cons node053 ?_
    refine nodesCovered_cons node054 ?_
    refine nodesCovered_cons node055 ?_
    refine nodesCovered_cons node056 ?_
    refine nodesCovered_cons node057 ?_
    refine nodesCovered_cons node058 ?_
    refine nodesCovered_cons node059 ?_
    refine nodesCovered_cons node060 ?_
    refine nodesCovered_cons node061 ?_
    refine nodesCovered_cons node062 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1)

private theorem children039 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 11]).all [[7, 56, 56, 11, 52]].contains = true := by
  decide +kernel

theorem node039 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 3 [7, 56, 56, 11] :=
  nodeCovered_branch children039 (by
    refine nodesCovered_cons node040 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2)

private theorem children064 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 7, 56]).all [[7, 56, 56, 7, 56, 59], [7, 56, 56, 7, 56, 57], [7, 56, 56, 7, 56, 56], [7, 56, 56, 7, 56, 31], [7, 56, 56, 7, 56, 27], [7, 56, 56, 7, 56, 25], [7, 56, 56, 7, 56, 15], [7, 56, 56, 7, 56, 11], [7, 56, 56, 7, 56, 7]].contains = true := by
  decide +kernel

theorem node064 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2 [7, 56, 56, 7, 56] :=
  nodeCovered_branch children064 (by
    refine nodesCovered_cons node065 ?_
    refine nodesCovered_cons node066 ?_
    refine nodesCovered_cons node067 ?_
    refine nodesCovered_cons node068 ?_
    refine nodesCovered_cons node069 ?_
    refine nodesCovered_cons node070 ?_
    refine nodesCovered_cons node071 ?_
    refine nodesCovered_cons node072 ?_
    refine nodesCovered_cons node073 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 1)

private theorem children063 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56, 7]).all [[7, 56, 56, 7, 56]].contains = true := by
  decide +kernel

theorem node063 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 3 [7, 56, 56, 7] :=
  nodeCovered_branch children063 (by
    refine nodesCovered_cons node064 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 2)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56, 56]).all [[7, 56, 56, 56], [7, 56, 56, 25], [7, 56, 56, 11], [7, 56, 56, 7]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 4 [7, 56, 56] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    refine nodesCovered_cons node015 ?_
    refine nodesCovered_cons node039 ?_
    refine nodesCovered_cons node063 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 3)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7, 56]).all [[7, 56, 56]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 5 [7, 56] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 4)

private theorem children001 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ [7]).all [[7, 56]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 6 [7] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0x203, 23⟩ []).all [[7]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0x203, 23⟩ := node000

end IndependentCoreHeavy0005
