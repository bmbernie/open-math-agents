import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0016

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves009 : List LeafMove := [
  ⟨0x373cb342cb, 0x102e058686c7cb818000, 8551, 0x6a83cb9725410⟩,
  ⟨0x373cb2c4d3, 0x104e098586c7cb818000, 8900, 0x6a8cb94327510⟩,
  ⟨0x373cb1c8e3, 0x108e118386c7cb818000, 8900, 0x6a8cb75329410⟩,
  ⟨0x373cb0dcb2, 0x10ca1901a6c7cb818000, 875, 0xa86549732cb10⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 28, 60, 44]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 28, 60, 44] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
  ⟨0x373c71c8e3, 0x108e118385c7cb818000, 10973, 0x68acb43297510⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 28, 60, 28]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 28, 60, 28] :=
  nodeCovered_of_slice ok010

private def moves012 : List LeafMove := [
  ⟨0x372cf342cb, 0x102e058687c6cb818000, 8551, 0x6a93cb8725410⟩,
  ⟨0x372cf2c4d3, 0x104e098587c6cb818000, 8900, 0x6a9cb84327510⟩,
  ⟨0x372cf1c8e3, 0x108e118387c6cb818000, 8900, 0x6a9cb75328410⟩,
  ⟨0x372cf0dcb2, 0x10ca1901a7c6cb818000, 875, 0xa96548732cb10⟩,
]

private theorem ok012 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 28, 44, 60]
      moves012 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 28, 44, 60] :=
  nodeCovered_of_slice ok012

private def moves013 : List LeafMove := [
]

private theorem ok013 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 28, 44, 52]
      moves013 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node013 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 28, 44, 52] :=
  nodeCovered_of_slice ok013

private def moves014 : List LeafMove := [
]

private theorem ok014 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 28, 44, 44]
      moves014 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node014 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 28, 44, 44] :=
  nodeCovered_of_slice ok014

private def moves015 : List LeafMove := [
]

private theorem ok015 :
    verifySharpSliceList 6 7 0x8400b 26 21 3 [3, 28, 44, 28]
      moves015 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node015 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x8400b, 21⟩ 3 [3, 28, 44, 28] :=
  nodeCovered_of_slice ok015

end IndependentCoreHeavy0016
