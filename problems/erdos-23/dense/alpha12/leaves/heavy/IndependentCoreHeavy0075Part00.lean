import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0075

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves005 : List LeafMove := [
  ⟨0x7e07e381f9, 0xe6038717887f038000, 9636, 0x8697b543c0a21⟩,
  ⟨0x7e07e381db, 0x6e038717887f038000, 9848, 0x9786ab1043c52⟩,
  ⟨0x7e07e381cf, 0x3e038717887f038000, 9636, 0x9786a210c3b54⟩,
]

private theorem ok005 :
    verifySharpSliceList 6 7 0x402d 27 22 2 [7, 56, 7, 56, 56]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x402d, 22⟩ 2 [7, 56, 7, 56, 56] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
  ⟨0x7e07e199ba, 0xea130337887f038000, 9633, 0x8697ab5431c20⟩,
  ⟨0x7e07e199b9, 0xe6130337887f038000, 9929, 0x8697b430c5a21⟩,
  ⟨0x7e07e199ae, 0xba130337887f038000, 10460, 0x8697a215c3b04⟩,
  ⟨0x7e07e199ab, 0xae130337887f038000, 10228, 0x9786ab5130c42⟩,
  ⟨0x7e07e199a7, 0x9e130337887f038000, 9929, 0x9786a215c0b43⟩,
  ⟨0x7e07e1999e, 0x7a130337887f038000, 10259, 0x9786ba4321c50⟩,
  ⟨0x7e07e1999b, 0x6e130337887f038000, 10460, 0x9786b430c1a52⟩,
  ⟨0x7e07e1998f, 0x3e130337887f038000, 9633, 0x9786ba0213c45⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x402d 27 22 2 [7, 56, 7, 56, 25]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x402d, 22⟩ 2 [7, 56, 7, 56, 25] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e07e0bd3c, 0xf21a0177887f038000, 9929, 0x8697a542c3b10⟩,
  ⟨0x7e07e0bd39, 0xe61a0177887f038000, 9633, 0x8697ba3540c12⟩,
  ⟨0x7e07e0bd35, 0xd61a0177887f038000, 10460, 0x9786a542c0b31⟩,
  ⟨0x7e07e0bd33, 0xce1a0177887f038000, 10259, 0x9786ab5410c32⟩,
  ⟨0x7e07e0bd1d, 0x761a0177887f038000, 10228, 0x9786ba3042c51⟩,
  ⟨0x7e07e0bd1b, 0x6e1a0177887f038000, 10460, 0x8697b103c4a25⟩,
  ⟨0x7e07e0bd17, 0x5e1a0177887f038000, 9633, 0x9786ab2104c53⟩,
  ⟨0x7e07e0bd0f, 0x3e1a0177887f038000, 9929, 0x9786b103c2a54⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x402d 27 22 2 [7, 56, 7, 56, 11]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x402d, 22⟩ 2 [7, 56, 7, 56, 11] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e07e07e39, 0xe61c00f7887f038000, 9636, 0x8697a543c0b21⟩,
  ⟨0x7e07e07e1b, 0x6e1c00f7887f038000, 9848, 0x9786ba1043c52⟩,
  ⟨0x7e07e07e0f, 0x3e1c00f7887f038000, 9636, 0x9786b210c3a54⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x402d 27 22 2 [7, 56, 7, 56, 7]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x402d, 22⟩ 2 [7, 56, 7, 56, 7] :=
  nodeCovered_of_slice ok008

end IndependentCoreHeavy0075
