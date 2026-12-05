import IndependentCoreHeavy0004Part00
import IndependentCoreHeavy0004Part01
import IndependentCoreHeavy0004Part02
import IndependentCoreHeavy0004Part03
import IndependentCoreHeavy0004Part04
import IndependentCoreHeavy0004Part05
import IndependentCoreHeavy0004Part06
import IndependentCoreHeavy0004Part07
import IndependentCoreHeavy0004Part08
import IndependentCoreHeavy0004Part09
import IndependentCoreHeavy0004Part10

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem children005 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 59]).all [[7, 56, 7, 56, 59, 56], [7, 56, 7, 56, 59, 28], [7, 56, 7, 56, 59, 25], [7, 56, 7, 56, 59, 13], [7, 56, 7, 56, 59, 11], [7, 56, 7, 56, 59, 7]].contains = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 59] :=
  nodeCovered_branch children005 (by
    refine nodesCovered_cons node006 ?_
    refine nodesCovered_cons node007 ?_
    refine nodesCovered_cons node008 ?_
    refine nodesCovered_cons node009 ?_
    refine nodesCovered_cons node010 ?_
    refine nodesCovered_cons node011 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children012 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 57]).all [[7, 56, 7, 56, 57, 58], [7, 56, 7, 56, 57, 57], [7, 56, 7, 56, 57, 56], [7, 56, 7, 56, 57, 30], [7, 56, 7, 56, 57, 27], [7, 56, 7, 56, 57, 26], [7, 56, 7, 56, 57, 25], [7, 56, 7, 56, 57, 15], [7, 56, 7, 56, 57, 14], [7, 56, 7, 56, 57, 11], [7, 56, 7, 56, 57, 7]].contains = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 57] :=
  nodeCovered_branch children012 (by
    refine nodesCovered_cons node013 ?_
    refine nodesCovered_cons node014 ?_
    refine nodesCovered_cons node015 ?_
    refine nodesCovered_cons node016 ?_
    refine nodesCovered_cons node017 ?_
    refine nodesCovered_cons node018 ?_
    refine nodesCovered_cons node019 ?_
    refine nodesCovered_cons node020 ?_
    refine nodesCovered_cons node021 ?_
    refine nodesCovered_cons node022 ?_
    refine nodesCovered_cons node023 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children024 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 56]).all [[7, 56, 7, 56, 56, 59], [7, 56, 7, 56, 56, 57], [7, 56, 7, 56, 56, 56], [7, 56, 7, 56, 56, 31], [7, 56, 7, 56, 56, 27], [7, 56, 7, 56, 56, 25], [7, 56, 7, 56, 56, 15], [7, 56, 7, 56, 56, 11], [7, 56, 7, 56, 56, 7]].contains = true := by
  decide +kernel

theorem node024 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 56] :=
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
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children034 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 31]).all [[7, 56, 7, 56, 31, 56], [7, 56, 7, 56, 31, 41], [7, 56, 7, 56, 31, 35], [7, 56, 7, 56, 31, 25], [7, 56, 7, 56, 31, 11], [7, 56, 7, 56, 31, 7]].contains = true := by
  decide +kernel

theorem node034 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 31] :=
  nodeCovered_branch children034 (by
    refine nodesCovered_cons node035 ?_
    refine nodesCovered_cons node036 ?_
    refine nodesCovered_cons node037 ?_
    refine nodesCovered_cons node038 ?_
    refine nodesCovered_cons node039 ?_
    refine nodesCovered_cons node040 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children041 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 27]).all [[7, 56, 7, 56, 27, 60], [7, 56, 7, 56, 27, 57], [7, 56, 7, 56, 27, 56], [7, 56, 7, 56, 27, 45], [7, 56, 7, 56, 27, 44], [7, 56, 7, 56, 27, 43], [7, 56, 7, 56, 27, 41], [7, 56, 7, 56, 27, 39], [7, 56, 7, 56, 27, 37], [7, 56, 7, 56, 27, 35], [7, 56, 7, 56, 27, 29], [7, 56, 7, 56, 27, 28], [7, 56, 7, 56, 27, 27], [7, 56, 7, 56, 27, 25], [7, 56, 7, 56, 27, 15], [7, 56, 7, 56, 27, 13], [7, 56, 7, 56, 27, 11], [7, 56, 7, 56, 27, 7]].contains = true := by
  decide +kernel

theorem node041 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 27] :=
  nodeCovered_branch children041 (by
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
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children060 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 25]).all [[7, 56, 7, 56, 25, 62], [7, 56, 7, 56, 25, 59], [7, 56, 7, 56, 25, 58], [7, 56, 7, 56, 25, 57], [7, 56, 7, 56, 25, 56], [7, 56, 7, 56, 25, 47], [7, 56, 7, 56, 25, 46], [7, 56, 7, 56, 25, 43], [7, 56, 7, 56, 25, 42], [7, 56, 7, 56, 25, 41], [7, 56, 7, 56, 25, 39], [7, 56, 7, 56, 25, 38], [7, 56, 7, 56, 25, 35], [7, 56, 7, 56, 25, 31], [7, 56, 7, 56, 25, 30], [7, 56, 7, 56, 25, 27], [7, 56, 7, 56, 25, 26], [7, 56, 7, 56, 25, 25], [7, 56, 7, 56, 25, 15], [7, 56, 7, 56, 25, 14], [7, 56, 7, 56, 25, 11], [7, 56, 7, 56, 25, 7]].contains = true := by
  decide +kernel

theorem node060 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 25] :=
  nodeCovered_branch children060 (by
    refine nodesCovered_cons node061 ?_
    refine nodesCovered_cons node062 ?_
    refine nodesCovered_cons node063 ?_
    refine nodesCovered_cons node064 ?_
    refine nodesCovered_cons node065 ?_
    refine nodesCovered_cons node066 ?_
    refine nodesCovered_cons node067 ?_
    refine nodesCovered_cons node068 ?_
    refine nodesCovered_cons node069 ?_
    refine nodesCovered_cons node070 ?_
    refine nodesCovered_cons node071 ?_
    refine nodesCovered_cons node072 ?_
    refine nodesCovered_cons node073 ?_
    refine nodesCovered_cons node074 ?_
    refine nodesCovered_cons node075 ?_
    refine nodesCovered_cons node076 ?_
    refine nodesCovered_cons node077 ?_
    refine nodesCovered_cons node078 ?_
    refine nodesCovered_cons node079 ?_
    refine nodesCovered_cons node080 ?_
    refine nodesCovered_cons node081 ?_
    refine nodesCovered_cons node082 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children083 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 15]).all [[7, 56, 7, 56, 15, 57], [7, 56, 7, 56, 15, 56], [7, 56, 7, 56, 15, 51], [7, 56, 7, 56, 15, 49], [7, 56, 7, 56, 15, 27], [7, 56, 7, 56, 15, 25], [7, 56, 7, 56, 15, 23], [7, 56, 7, 56, 15, 19], [7, 56, 7, 56, 15, 15], [7, 56, 7, 56, 15, 11], [7, 56, 7, 56, 15, 7]].contains = true := by
  decide +kernel

theorem node083 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 15] :=
  nodeCovered_branch children083 (by
    refine nodesCovered_cons node084 ?_
    refine nodesCovered_cons node085 ?_
    refine nodesCovered_cons node086 ?_
    refine nodesCovered_cons node087 ?_
    refine nodesCovered_cons node088 ?_
    refine nodesCovered_cons node089 ?_
    refine nodesCovered_cons node090 ?_
    refine nodesCovered_cons node091 ?_
    refine nodesCovered_cons node092 ?_
    refine nodesCovered_cons node093 ?_
    refine nodesCovered_cons node094 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children095 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 11]).all [[7, 56, 7, 56, 11, 61], [7, 56, 7, 56, 11, 60], [7, 56, 7, 56, 11, 59], [7, 56, 7, 56, 11, 57], [7, 56, 7, 56, 11, 56], [7, 56, 7, 56, 11, 55], [7, 56, 7, 56, 11, 53], [7, 56, 7, 56, 11, 52], [7, 56, 7, 56, 11, 51], [7, 56, 7, 56, 11, 49], [7, 56, 7, 56, 11, 31], [7, 56, 7, 56, 11, 29], [7, 56, 7, 56, 11, 28], [7, 56, 7, 56, 11, 27], [7, 56, 7, 56, 11, 25], [7, 56, 7, 56, 11, 23], [7, 56, 7, 56, 11, 21], [7, 56, 7, 56, 11, 19], [7, 56, 7, 56, 11, 15], [7, 56, 7, 56, 11, 13], [7, 56, 7, 56, 11, 11], [7, 56, 7, 56, 11, 7]].contains = true := by
  decide +kernel

theorem node095 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 11] :=
  nodeCovered_branch children095 (by
    refine nodesCovered_cons node096 ?_
    refine nodesCovered_cons node097 ?_
    refine nodesCovered_cons node098 ?_
    refine nodesCovered_cons node099 ?_
    refine nodesCovered_cons node100 ?_
    refine nodesCovered_cons node101 ?_
    refine nodesCovered_cons node102 ?_
    refine nodesCovered_cons node103 ?_
    refine nodesCovered_cons node104 ?_
    refine nodesCovered_cons node105 ?_
    refine nodesCovered_cons node106 ?_
    refine nodesCovered_cons node107 ?_
    refine nodesCovered_cons node108 ?_
    refine nodesCovered_cons node109 ?_
    refine nodesCovered_cons node110 ?_
    refine nodesCovered_cons node111 ?_
    refine nodesCovered_cons node112 ?_
    refine nodesCovered_cons node113 ?_
    refine nodesCovered_cons node114 ?_
    refine nodesCovered_cons node115 ?_
    refine nodesCovered_cons node116 ?_
    refine nodesCovered_cons node117 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children118 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56, 7]).all [[7, 56, 7, 56, 7, 59], [7, 56, 7, 56, 7, 57], [7, 56, 7, 56, 7, 56], [7, 56, 7, 56, 7, 31], [7, 56, 7, 56, 7, 27], [7, 56, 7, 56, 7, 25], [7, 56, 7, 56, 7, 15], [7, 56, 7, 56, 7, 11], [7, 56, 7, 56, 7, 7]].contains = true := by
  decide +kernel

theorem node118 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2 [7, 56, 7, 56, 7] :=
  nodeCovered_branch children118 (by
    refine nodesCovered_cons node119 ?_
    refine nodesCovered_cons node120 ?_
    refine nodesCovered_cons node121 ?_
    refine nodesCovered_cons node122 ?_
    refine nodesCovered_cons node123 ?_
    refine nodesCovered_cons node124 ?_
    refine nodesCovered_cons node125 ?_
    refine nodesCovered_cons node126 ?_
    refine nodesCovered_cons node127 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1)

private theorem children004 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7, 56]).all [[7, 56, 7, 56, 59], [7, 56, 7, 56, 57], [7, 56, 7, 56, 56], [7, 56, 7, 56, 31], [7, 56, 7, 56, 27], [7, 56, 7, 56, 25], [7, 56, 7, 56, 15], [7, 56, 7, 56, 11], [7, 56, 7, 56, 7]].contains = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 3 [7, 56, 7, 56] :=
  nodeCovered_branch children004 (by
    refine nodesCovered_cons node005 ?_
    refine nodesCovered_cons node012 ?_
    refine nodesCovered_cons node024 ?_
    refine nodesCovered_cons node034 ?_
    refine nodesCovered_cons node041 ?_
    refine nodesCovered_cons node060 ?_
    refine nodesCovered_cons node083 ?_
    refine nodesCovered_cons node095 ?_
    refine nodesCovered_cons node118 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 2)

private theorem children003 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56, 7]).all [[7, 56, 7, 56]].contains = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 4 [7, 56, 7] :=
  nodeCovered_branch children003 (by
    refine nodesCovered_cons node004 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 3)

private theorem children002 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7, 56]).all [[7, 56, 7]].contains = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 5 [7, 56] :=
  nodeCovered_branch children002 (by
    refine nodesCovered_cons node003 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 4)

private theorem children001 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ [7]).all [[7, 56]].contains = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 6 [7] :=
  nodeCovered_branch children001 (by
    refine nodesCovered_cons node002 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 5)

private theorem children000 :
    (nodeChildren 6 7 ⟨26, 0xd, 23⟩ []).all [[7]].contains = true := by
  decide +kernel

theorem node000 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 7 [] :=
  nodeCovered_branch children000 (by
    refine nodesCovered_cons node001 ?_
    exact nodesCovered_nil 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 6)

theorem checked :
    SeedCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ := node000

end IndependentCoreHeavy0004
