import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0007

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves005 : List LeafMove := [
  ⟨0x7e38e381f9, 0xe6038707878f038000, 1114, 0x6543bca987021⟩,
  ⟨0x7e38e381db, 0x6e038707878f038000, 1152, 0x643c5ab987102⟩,
  ⟨0x7e38e381cf, 0x3e038707878f038000, 1167, 0x63cb54a987210⟩,
]

private theorem ok005 :
    verifySharpSliceList 6 7 0x400b 26 22 2 [7, 56, 56, 56, 56]
      moves005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node005 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x400b, 22⟩ 2 [7, 56, 56, 56, 56] :=
  nodeCovered_of_slice ok005

private def moves006 : List LeafMove := [
  ⟨0x7e38e199ba, 0xea130327878f038000, 1116, 0x6543abc987120⟩,
  ⟨0x7e38e199b9, 0xe6130327878f038000, 1115, 0x6435bca987021⟩,
  ⟨0x7e38e199ae, 0xba130327878f038000, 1151, 0x653c4ba987210⟩,
  ⟨0x7e38e199ab, 0xae130327878f038000, 1130, 0x6354cab987012⟩,
  ⟨0x7e38e199a7, 0x9e130327878f038000, 1174, 0x65cba43987210⟩,
  ⟨0x7e38e1999e, 0x7a130327878f038000, 1148, 0x643c5ba987210⟩,
  ⟨0x7e38e1999b, 0x6e130327878f038000, 1156, 0x643ca5b987012⟩,
  ⟨0x7e38e1998f, 0x3e130327878f038000, 1171, 0x63cba54987210⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x400b 26 22 2 [7, 56, 56, 56, 25]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x400b, 22⟩ 2 [7, 56, 56, 56, 25] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e38e0bd3c, 0xf21a0167878f038000, 1115, 0x6543acb987210⟩,
  ⟨0x7e38e0bd39, 0xe61a0167878f038000, 1116, 0x6354bac987012⟩,
  ⟨0x7e38e0bd35, 0xd61a0167878f038000, 1156, 0x654cb3a987201⟩,
  ⟨0x7e38e0bd33, 0xce1a0167878f038000, 1148, 0x654c3ab987102⟩,
  ⟨0x7e38e0bd1d, 0x761a0167878f038000, 1130, 0x6435cba987201⟩,
  ⟨0x7e38e0bd1b, 0x6e1a0167878f038000, 1151, 0x634c5ab987102⟩,
  ⟨0x7e38e0bd17, 0x5e1a0167878f038000, 1171, 0x64cab35987102⟩,
  ⟨0x7e38e0bd0f, 0x3e1a0167878f038000, 1174, 0x63cab54987102⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x400b 26 22 2 [7, 56, 56, 56, 11]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x400b, 22⟩ 2 [7, 56, 56, 56, 11] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e38e07e39, 0xe61c00e7878f038000, 1114, 0x6543acb987021⟩,
  ⟨0x7e38e07e1b, 0x6e1c00e7878f038000, 1152, 0x643c5ba987102⟩,
  ⟨0x7e38e07e0f, 0x3e1c00e7878f038000, 1167, 0x63ca54b987210⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x400b 26 22 2 [7, 56, 56, 56, 7]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x400b, 22⟩ 2 [7, 56, 56, 56, 7] :=
  nodeCovered_of_slice ok008

end IndependentCoreHeavy0007
