import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0016

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves001 : List LeafMove := [
  ⟨0x7e38e381c7, 0x101e038707878f038000, 1178, 0x6acb543987210⟩,
  ⟨0x7e38e199a6, 0x109a130327878f038000, 1117, 0x65a43cb987210⟩,
  ⟨0x7e38e189c7, 0x101e138307878f038000, 1145, 0x6bc543a987210⟩,
  ⟨0x7e38e181e7, 0x109e038307878f038000, 1145, 0x6cb543a987210⟩,
  ⟨0x7e38e0bd34, 0x10d21a0167878f038000, 1131, 0x6a543cb987210⟩,
  ⟨0x7e38e07e38, 0x10e21c00e7878f038000, 1104, 0x6a543cb987210⟩,
]

private theorem ok001 :
    verifySharpSliceList 6 7 0x8400b 26 21 6 [7]
      moves001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 6 [7] :=
  nodeCovered_of_slice ok001

private def moves005 : List LeafMove := [
  ⟨0x3f1cb342cb, 0x102e058686c5cf818000, 8551, 0x6a73cb9825410⟩,
  ⟨0x3f1cb2c4d3, 0x104e098586c5cf818000, 8900, 0x6a7cb94328510⟩,
  ⟨0x3f1cb1c8e3, 0x108e118386c5cf818000, 8900, 0x6a7cb85329410⟩,
  ⟨0x3f1cb0dcb2, 0x10ca1901a6c5cf818000, 875, 0xa76549832cb10⟩,
]

private theorem ok005 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 60, 28, 44]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 60, 28, 44] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
  ⟨0x3f1c71c8e3, 0x108e118385c5cf818000, 10973, 0x67acb43298510⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 60, 28, 28]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 60, 28, 28] :=
  nodeCovered_of_slice ok006

end IndependentCoreHeavy0016
