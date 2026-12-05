import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0008

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves001 : List LeafMove := [
  ⟨0x7e38e381f8, 0xe0438f07878f038000, 4132, 0x65437ba98c210⟩,
  ⟨0x7e38e381d9, 0x64438f07878f038000, 6523, 0x6437b5a98c021⟩,
  ⟨0x7e38e381cb, 0x2c438f07878f038000, 8798, 0x63754ba98c102⟩,
  ⟨0x7e38e381c7, 0x1c438f07878f038000, 11465, 0x67543ba98c210⟩,
]

private theorem ok001 :
    verifySharpSliceList 6 7 0x84b 26 21 6 [7]
      moves001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x84b, 21⟩ 6 [7] :=
  nodeCovered_of_slice ok001

private def moves005 : List LeafMove := [
  ⟨0x372cd388db, 0x6c518f0746cb818000, 11169, 0x67cb543a98210⟩,
  ⟨0x372cd388d7, 0x5c518f0746cb818000, 11169, 0x67cb5429a8310⟩,
  ⟨0x372cd388cf, 0x3c518f0746cb818000, 11169, 0x67cb5328a9410⟩,
  ⟨0x372cd348db, 0x6c518e8746cb818000, 11178, 0x6752b4ca98310⟩,
  ⟨0x372cd2c8db, 0x6c518d8746cb818000, 11178, 0x6752b3ca89410⟩,
  ⟨0x372cd1c8f3, 0xcc518b8746cb818000, 11191, 0x67bc5429a8310⟩,
  ⟨0x372cd1c8eb, 0xac518b8746cb818000, 11191, 0x67bc5328a9410⟩,
  ⟨0x372cd1c8db, 0x6c518b8746cb818000, 11185, 0x67c243ba98510⟩,
]

private theorem ok005 :
    verifySharpSliceList 6 7 0x84b 26 21 3 [3, 28, 44, 52]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x84b, 21⟩ 3 [3, 28, 44, 52] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
  ⟨0x372cb348db, 0x6c518e86c6cb818000, 11178, 0x6752b3c98a410⟩,
  ⟨0x372cb1c8f3, 0xcc518b86c6cb818000, 11222, 0x6732b5c98a410⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x84b 26 21 3 [3, 28, 44, 44]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x84b, 21⟩ 3 [3, 28, 44, 44] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x372c7348f3, 0xcc518e85c6cb818000, 11191, 0x67bc542a98310⟩,
  ⟨0x372c7348eb, 0xac518e85c6cb818000, 11191, 0x67bc53289a410⟩,
  ⟨0x372c7348db, 0x6c518e85c6cb818000, 11185, 0x67c243b9a8510⟩,
  ⟨0x372c72c8f3, 0xcc518d85c6cb818000, 11222, 0x6732b5ca89410⟩,
  ⟨0x372c71c8f3, 0xcc518b85c6cb818000, 11245, 0x67432bca98510⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x84b 26 21 3 [3, 28, 44, 28]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x84b, 21⟩ 3 [3, 28, 44, 28] :=
  nodeCovered_of_slice ok007

end IndependentCoreHeavy0008
