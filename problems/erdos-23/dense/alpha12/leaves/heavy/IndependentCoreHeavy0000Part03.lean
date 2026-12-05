import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0000

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves047 : List LeafMove := [
  ⟨0x7e38e07ec7, 0x1c1d80e7878f038000, 3521, 0x6b54310987ca2⟩,
  ⟨0x7e38e07e4f, 0x3c1c80e7878f038000, 1930, 0x6354bc9870a21⟩,
  ⟨0x7e38e077e3, 0x8c0f80e7878f038000, 3520, 0x6b43598710ca2⟩,
  ⟨0x7e38e077c7, 0x1c0f80e7878f038000, 5117, 0x6b43210987ca5⟩,
  ⟨0x7e38e076ed, 0xb40d80e7878f038000, 1929, 0x6354cb9870a21⟩,
  ⟨0x7e38e076e7, 0x9c0d80e7878f038000, 2162, 0x6bc54398710a2⟩,
  ⟨0x7e38e076cf, 0x3c0d80e7878f038000, 3519, 0x63b4c109875a2⟩,
  ⟨0x7e38e073f9, 0xe40780e7878f038000, 1930, 0x6354cb9870a21⟩,
  ⟨0x7e38e073f3, 0xcc0780e7878f038000, 2162, 0x6cb35498710a2⟩,
  ⟨0x7e38e073db, 0x6c0780e7878f038000, 3519, 0x63c4b109875a2⟩,
  ⟨0x7e38e073d7, 0x5c0780e7878f038000, 3671, 0x643cb2198705a⟩,
  ⟨0x7e38e073cf, 0x3c0780e7878f038000, 5117, 0x63cb98721054a⟩,
  ⟨0x7e38e072f7, 0xdc0580e7878f038000, 3520, 0x6c54398710ba2⟩,
  ⟨0x7e38e071fb, 0xec0380e7878f038000, 3521, 0x6c54310987ba2⟩,
  ⟨0x7e38e071df, 0x7c0380e7878f038000, 5117, 0x6c43210987ba5⟩,
]

private theorem ok047 :
    verifySharpSliceList 6 7 0xb 26 23 2 [7, 56, 56, 56, 7]
      moves047 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node047 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xb, 23⟩ 2 [7, 56, 56, 56, 7] :=
  nodeCovered_of_slice ok047

end IndependentCoreHeavy0000
