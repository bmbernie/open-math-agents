import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0013

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves004 : List LeafMove := [
  ⟨0x7e38e071f9, 0xe503c0e3878f038000, 337, 0x69ba543c87021⟩,
  ⟨0x7e38e071db, 0x6d03c0e3878f038000, 7102, 0x968ba71043c25⟩,
  ⟨0x7e38e071cf, 0x3d03c0e3878f038000, 337, 0x9687210cba354⟩,
]

private theorem ok004 :
    verifySharpSliceList 6 7 0x2203 26 22 3 [7, 56, 56, 56]
      moves004 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node004 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2203, 22⟩ 3 [7, 56, 56, 56] :=
  nodeCovered_of_slice ok004

private def moves005 : List LeafMove := [
  ⟨0x7e386669ba, 0xe91344c1978f038000, 1396, 0x95618743cba20⟩,
  ⟨0x7e386669b9, 0xe51344c1978f038000, 253, 0x695bac4387210⟩,
  ⟨0x7e386669ae, 0xb91344c1978f038000, 1396, 0x6593ba21c8740⟩,
  ⟨0x7e386669ab, 0xad1344c1978f038000, 2626, 0x965c8ba713240⟩,
  ⟨0x7e386669a7, 0x9d1344c1978f038000, 253, 0x96587c21ba430⟩,
  ⟨0x7e3866699e, 0x791344c1978f038000, 3100, 0x9628743ba15c0⟩,
  ⟨0x7e3866699b, 0x6d1344c1978f038000, 251, 0x69cba54387120⟩,
  ⟨0x7e3866698f, 0x3d1344c1978f038000, 251, 0x96c87521ba340⟩,
]

private theorem ok005 :
    verifySharpSliceList 6 7 0x2203 26 22 3 [7, 56, 56, 25]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2203, 22⟩ 3 [7, 56, 56, 25] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
  ⟨0x7e382f4d3c, 0xf11a4680b78f038000, 585, 0x9654c87ba3210⟩,
  ⟨0x7e382f4d39, 0xe51a4680b78f038000, 4685, 0x5469bac387201⟩,
  ⟨0x7e382f4d35, 0xd51a4680b78f038000, 4685, 0x549687c2ba301⟩,
  ⟨0x7e382f4d33, 0xcd1a4680b78f038000, 584, 0x9654c87ba3210⟩,
  ⟨0x7e382f4d1d, 0x751a4680b78f038000, 2010, 0x4965238ba7c01⟩,
  ⟨0x7e382f4d1b, 0x6d1a4680b78f038000, 188, 0x694cba5387210⟩,
  ⟨0x7e382f4d17, 0x5d1a4680b78f038000, 188, 0x964c8752ba310⟩,
  ⟨0x7e382f4d0f, 0x3d1a4680b78f038000, 2633, 0x96c87ba543210⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x2203 26 22 3 [7, 56, 56, 11]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2203, 22⟩ 3 [7, 56, 56, 11] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e381f8e39, 0xe51c4700778f038000, 3284, 0x543968ba7c021⟩,
  ⟨0x7e381f8e1b, 0x6d1c4700778f038000, 4882, 0x4396c8ba75102⟩,
  ⟨0x7e381f8e0f, 0x3d1c4700778f038000, 353, 0x963c548ba7210⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x2203 26 22 3 [7, 56, 56, 7]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2203, 22⟩ 3 [7, 56, 56, 7] :=
  nodeCovered_of_slice ok007

end IndependentCoreHeavy0013
