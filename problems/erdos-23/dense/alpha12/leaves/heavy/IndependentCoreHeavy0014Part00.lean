import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0014

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves001 : List LeafMove := [
  ⟨0x7e07e38e38, 0xe03c0f13887f038000, 2519, 0x6854379bac210⟩,
  ⟨0x7e07e38e19, 0x643c0f13887f038000, 3830, 0x6843759bac021⟩,
  ⟨0x7e07e38e0b, 0x2c3c0f13887f038000, 5995, 0x6837549bac102⟩,
  ⟨0x7e07e38e07, 0x1c3c0f13887f038000, 8232, 0x6875439bac210⟩,
  ⟨0x7e03738e27, 0x9c3c0f11c83f038000, 11070, 0x67c89435ba102⟩,
  ⟨0x7623738e27, 0x9c3c0f11ca3b038000, 1146, 0x68c94357ba102⟩,
  ⟨0x7607e38e27, 0x9c3c0f13887b038000, 1093, 0x68c43957ba210⟩,
]

private theorem ok001 :
    verifySharpSliceList 6 7 0x465 26 21 6 [7]
      moves001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 6 [7] :=
  nodeCovered_of_slice ok001

private def moves006 : List LeafMove := [
  ⟨0x372373cb23, 0x8c360f91ca3b818000, 10195, 0x687a95b32c104⟩,
  ⟨0x372373cb13, 0x4c360f91ca3b818000, 5511, 0x86a7b4329c105⟩,
  ⟨0x372373c723, 0x8c2e0f91ca3b818000, 5512, 0x86a7b4329c105⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x465 26 21 2 [3, 28, 35, 28, 60]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 2 [3, 28, 35, 28, 60] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x372372cf23, 0x8c3e0d91ca3b818000, 10195, 0x687b95a32c104⟩,
  ⟨0x372372cf13, 0x4c3e0d91ca3b818000, 5511, 0x86b7a4329c105⟩,
  ⟨0x372372cd39, 0xe43a0d91ca3b818000, 12623, 0x7689ba5243c01⟩,
  ⟨0x372372cd33, 0xcc3a0d91ca3b818000, 8971, 0x687c9a2b54310⟩,
  ⟨0x372372cd2b, 0xac3a0d91ca3b818000, 8971, 0x687c9b2a53410⟩,
  ⟨0x372372cd27, 0x9c3a0d91ca3b818000, 11424, 0x67829cba51043⟩,
  ⟨0x372372cd1b, 0x6c3a0d91ca3b818000, 7781, 0x867cba2439510⟩,
  ⟨0x372372cd17, 0x5c3a0d91ca3b818000, 8067, 0x8672cab943105⟩,
  ⟨0x372372cd0f, 0x3c3a0d91ca3b818000, 8067, 0x8672cba934105⟩,
  ⟨0x372372cb33, 0xcc360d91ca3b818000, 8163, 0x687c932ba5410⟩,
  ⟨0x372372cb17, 0x5c360d91ca3b818000, 8066, 0x8672cba934510⟩,
  ⟨0x372372c733, 0xcc2e0d91ca3b818000, 7782, 0x867cab4329105⟩,
  ⟨0x372372c727, 0x9c2e0d91ca3b818000, 8065, 0x8672cba934510⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x465 26 21 2 [3, 28, 35, 28, 44]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 2 [3, 28, 35, 28, 44] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x372371cf23, 0x8c3e0b91ca3b818000, 5512, 0x86b7a4329c105⟩,
  ⟨0x372371cb33, 0xcc360b91ca3b818000, 7782, 0x867cba4329105⟩,
  ⟨0x372371cb27, 0x9c360b91ca3b818000, 8065, 0x8672cab934510⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x465 26 21 2 [3, 28, 35, 28, 28]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x465, 21⟩ 2 [3, 28, 35, 28, 28] :=
  nodeCovered_of_slice ok008

end IndependentCoreHeavy0014
