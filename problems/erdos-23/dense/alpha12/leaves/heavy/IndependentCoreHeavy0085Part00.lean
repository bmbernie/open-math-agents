import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0085

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves002 : List LeafMove := [
  ⟨0x7e07e18e07, 0x201c1c2b17887f038000, 10207, 0x8697cba435210⟩,
  ⟨0x7e07e18a56, 0x205814ab17887f038000, 9825, 0x8697cb34a5021⟩,
  ⟨0x7e07e188dc, 0x207011ab17887f038000, 10221, 0x8697bca432510⟩,
  ⟨0x7e07e18666, 0x20980cab17887f038000, 10221, 0x8697cba430521⟩,
  ⟨0x7e07e182f4, 0x20d005ab17887f038000, 9825, 0x8697bc43a5210⟩,
  ⟨0x7e07e181f8, 0x20e003ab17887f038000, 10207, 0x8697bca435210⟩,
  ⟨0x7e07638e07, 0x201c1c2f15887f038000, 10207, 0x86a7cb9435210⟩,
  ⟨0x7e07638a56, 0x205814af15887f038000, 9825, 0x86a7cb3495021⟩,
  ⟨0x7e076388dc, 0x207011af15887f038000, 10221, 0x86a7bc9432510⟩,
  ⟨0x7e07638666, 0x20980caf15887f038000, 10221, 0x86a7cb9430521⟩,
  ⟨0x7e076382f4, 0x20d005af15887f038000, 9825, 0x86a7bc4395210⟩,
  ⟨0x7e076381f8, 0x20e003af15887f038000, 10207, 0x86a7bc9435210⟩,
  ⟨0x7e03e38e07, 0x201c1c2f17883f038000, 10530, 0x68a97543bc102⟩,
  ⟨0x7e03e38723, 0x208c0e2f17883f038000, 10527, 0x68a97543cb102⟩,
  ⟨0x7e03e38666, 0x20980caf17883f038000, 10528, 0x68a97435bc012⟩,
  ⟨0x7e03e38372, 0x20c806af17883f038000, 10528, 0x68a97543cb102⟩,
  ⟨0x7e03e382f4, 0x20d005af17883f038000, 10527, 0x68a97354bc102⟩,
  ⟨0x7e03e381f8, 0x20e003af17883f038000, 10530, 0x68a97543cb102⟩,
]

private theorem ok002 :
    verifySharpSliceList 6 7 0x10016d 27 20 5 [7, 56]
      moves002 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node002 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ 5 [7, 56] :=
  nodeCovered_of_slice ok002

private def moves003 : List LeafMove := [
  ⟨0x7607e38e07, 0x201c1c2f17887b038000, 10207, 0x86a9cb7435210⟩,
  ⟨0x7607e38a56, 0x205814af17887b038000, 9825, 0x86a9cb3475021⟩,
  ⟨0x7607e388dc, 0x207011af17887b038000, 10221, 0x86a9bc7432510⟩,
  ⟨0x7607e38666, 0x20980caf17887b038000, 10221, 0x86a9cb7430521⟩,
  ⟨0x7607e382f4, 0x20d005af17887b038000, 9825, 0x86a9bc4375210⟩,
  ⟨0x7607e381f8, 0x20e003af17887b038000, 10207, 0x86a9bc7435210⟩,
]

private theorem ok003 :
    verifySharpSliceList 6 7 0x10016d 27 20 5 [7, 24]
      moves003 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node003 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ 5 [7, 24] :=
  nodeCovered_of_slice ok003

private def moves004 : List LeafMove := [
  ⟨0x372371cb13, 0x204c162b95ca3b818000, 10527, 0x86a97432cb105⟩,
  ⟨0x372371c95a, 0x206812ab95ca3b818000, 10528, 0x86a97432cb105⟩,
  ⟨0x372371c8dc, 0x207011ab95ca3b818000, 10530, 0x86a97432cb105⟩,
  ⟨0x372371c723, 0x208c0e2b95ca3b818000, 10530, 0x86a97432bc105⟩,
  ⟨0x372371c372, 0x20c806ab95ca3b818000, 10528, 0x86a97324bc015⟩,
  ⟨0x372371c1f8, 0x20e003ab95ca3b818000, 10527, 0x86a97243bc105⟩,
]

private theorem ok004 :
    verifySharpSliceList 6 7 0x10016d 27 20 6 [3]
      moves004 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x10016d, 20⟩ 6 [3] :=
  nodeCovered_of_slice ok004

end IndependentCoreHeavy0085
