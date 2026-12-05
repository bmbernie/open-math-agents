import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0012

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves035 : List LeafMove := [
  ⟨0x371c8dcf23, 0x8c1e0b9a35cb818000, 9586, 0x9687ba432c105⟩,
  ⟨0x371c8dcb72, 0xc8168b9a35cb818000, 9502, 0x9687b432ac150⟩,
  ⟨0x371c8dcb63, 0x8c168b9a35cb818000, 10203, 0x9687ba032c514⟩,
  ⟨0x371c8dcb33, 0xcc160b9a35cb818000, 9530, 0x9687c32a4b510⟩,
  ⟨0x371c8dc9f8, 0xe0138b9a35cb818000, 9530, 0x9687b43a2c510⟩,
  ⟨0x371c8dc9e9, 0xa4138b9a35cb818000, 9968, 0x9687b3a02c541⟩,
  ⟨0x371c8dc9e3, 0x8c138b9a35cb818000, 9690, 0x8796ab102c543⟩,
  ⟨0x371c8dc97a, 0xe8128b9a35cb818000, 9502, 0x9687c243ab051⟩,
  ⟨0x371c8dc96b, 0xac128b9a35cb818000, 9968, 0x9687c2a03b541⟩,
  ⟨0x371c8dc8fc, 0xf0118b9a35cb818000, 9586, 0x9687ca432b105⟩,
  ⟨0x371c8dc8ed, 0xb4118b9a35cb818000, 10203, 0x9687ca032b514⟩,
  ⟨0x371c8dc8e7, 0x9c118b9a35cb818000, 9690, 0x8796ac102b543⟩,
]

private theorem ok035 :
    verifySharpSliceList 6 7 0x73 26 21 2 [3, 28, 28, 35, 28]
      moves035 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node035 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x73, 21⟩ 2 [3, 28, 28, 35, 28] :=
  nodeCovered_of_slice ok035

end IndependentCoreHeavy0012
