import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0000

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves005 : List LeafMove := [
  ⟨0x7e38e3b1c7, 0x1c038767878f038000, 3521, 0x6a54310987cb2⟩,
]

private theorem ok005 :
    verifySharpSliceList 6 7 0xb 26 23 2 [7, 56, 56, 56, 59]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 59] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
  ⟨0x7e38e393c7, 0x1c078727878f038000, 1930, 0x6354ab9870c21⟩,
  ⟨0x7e38e391cf, 0x3c038727878f038000, 1930, 0x6354ac9870b21⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0xb 26 23 2 [7, 56, 56, 56, 57]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 57] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
]

private theorem ok007 :
    verifySharpSliceList 6 7 0xb 26 23 2 [7, 56, 56, 56, 56]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 56] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e38e1f8c7, 0x1c1183e7878f038000, 3520, 0x6a43598710bc2⟩,
  ⟨0x7e38e1f1e3, 0x8c0383e7878f038000, 3520, 0x6a43598710cb2⟩,
  ⟨0x7e38e1f1c7, 0x1c0383e7878f038000, 5117, 0x6a43210987cb5⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0xb 26 23 2 [7, 56, 56, 56, 31]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 31] :=
  nodeCovered_of_slice ok008

private def moves010 : List LeafMove := [
  ⟨0x7e38e1bb47, 0x1c168367878f038000, 1929, 0x6354ba9870c21⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 45]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 45] :=
  nodeCovered_of_slice ok010

private def moves011 : List LeafMove := [
]

private theorem ok011 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 44]
      moves011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node011 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 44] :=
  nodeCovered_of_slice ok011

private def moves012 : List LeafMove := [
  ⟨0x7e38e1b9e5, 0x94138367878f038000, 1890, 0x6543ab9870c12⟩,
  ⟨0x7e38e1b9cd, 0x34138367878f038000, 1889, 0x6345ba9870c12⟩,
  ⟨0x7e38e1b9c7, 0x1c138367878f038000, 2162, 0x6ab54398710c2⟩,
]

private theorem ok012 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 39]
      moves012 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node012 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 39] :=
  nodeCovered_of_slice ok012

private def moves013 : List LeafMove := [
  ⟨0x7e38e1b967, 0x9c128367878f038000, 1890, 0x6543ac9870b12⟩,
  ⟨0x7e38e1b94f, 0x3c128367878f038000, 1952, 0x634ca59870b12⟩,
]

private theorem ok013 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 37]
      moves013 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node013 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 37] :=
  nodeCovered_of_slice ok013

private def moves014 : List LeafMove := [
]

private theorem ok014 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 35]
      moves014 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node014 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 35] :=
  nodeCovered_of_slice ok014

private def moves015 : List LeafMove := [
  ⟨0x7e38e1b3e5, 0x94078367878f038000, 1952, 0x634ba59870c12⟩,
  ⟨0x7e38e1b3c7, 0x1c078367878f038000, 3519, 0x63a4b109875c2⟩,
]

private theorem ok015 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 15]
      moves015 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node015 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 15] :=
  nodeCovered_of_slice ok015

private def moves016 : List LeafMove := [
  ⟨0x7e38e1b367, 0x9c068367878f038000, 1889, 0x6345ca9870b12⟩,
]

private theorem ok016 :
    verifySharpSliceList 6 7 0xb 26 23 1 [7, 56, 56, 56, 27, 13]
      moves016 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node016 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 1 [7, 56, 56, 56, 27, 13] :=
  nodeCovered_of_slice ok016

end IndependentCoreHeavy0000
