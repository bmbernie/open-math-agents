import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0060

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves006 : List LeafMove := [
  ⟨0x7e07e38e19, 0x641c2f17887f038000, 4629, 0x8643a975c0b21⟩,
  ⟨0x7e07e38e0b, 0x2c1c2f17887f038000, 10564, 0x86a97354b10c2⟩,
  ⟨0x7e07e38e07, 0x1c1c2f17887f038000, 10580, 0x86a97543b210c⟩,
]

private theorem ok006 :
    verifySharpSliceList 6 7 0x16d 27 21 1 [7, 56, 7, 56, 56, 56]
      moves006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node006 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 1 [7, 56, 7, 56, 56, 56] :=
  nodeCovered_of_slice ok006

private def moves007 : List LeafMove := [
  ⟨0x7e07e38678, 0xe00caf17887f038000, 4629, 0x8643a975b0c21⟩,
  ⟨0x7e07e3866a, 0xa80caf17887f038000, 10538, 0x86a97354cb102⟩,
  ⟨0x7e07e38669, 0xa40caf17887f038000, 7649, 0x863a97054cb21⟩,
  ⟨0x7e07e38666, 0x980caf17887f038000, 10537, 0x86a97543bc210⟩,
  ⟨0x7e07e38663, 0x8c0caf17887f038000, 10861, 0x86a9705431cb2⟩,
  ⟨0x7e07e3865a, 0x680caf17887f038000, 4613, 0x8643a975cb102⟩,
  ⟨0x7e07e38659, 0x640caf17887f038000, 4776, 0x8643a9705cb21⟩,
  ⟨0x7e07e3864e, 0x380caf17887f038000, 7608, 0x863a9745021cb⟩,
  ⟨0x7e07e3864b, 0x2c0caf17887f038000, 10677, 0x86a97340bc512⟩,
  ⟨0x7e07e38647, 0x1c0caf17887f038000, 10676, 0x86a97430bc521⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x16d 27 21 1 [7, 56, 7, 56, 56, 25]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 1 [7, 56, 7, 56, 56, 25] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x7e07e382f8, 0xe005af17887f038000, 10564, 0x86a97354c10b2⟩,
  ⟨0x7e07e382f4, 0xd005af17887f038000, 10537, 0x86a97354cb102⟩,
  ⟨0x7e07e382f1, 0xc405af17887f038000, 10861, 0x86a9703541bc2⟩,
  ⟨0x7e07e382dc, 0x7005af17887f038000, 7608, 0x863a9745210bc⟩,
  ⟨0x7e07e382d9, 0x6405af17887f038000, 10677, 0x86a97340cb512⟩,
  ⟨0x7e07e382d5, 0x5405af17887f038000, 10858, 0x86a97043cb215⟩,
  ⟨0x7e07e382d3, 0x4c05af17887f038000, 10928, 0x86a971043cb52⟩,
  ⟨0x7e07e382cd, 0x3405af17887f038000, 7661, 0x863a9705421cb⟩,
  ⟨0x7e07e382cb, 0x2c05af17887f038000, 7685, 0x863a9710cb542⟩,
  ⟨0x7e07e382c7, 0x1c05af17887f038000, 10811, 0x86a97310bc542⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x16d 27 21 1 [7, 56, 7, 56, 56, 11]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 1 [7, 56, 7, 56, 56, 11] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x7e07e381f8, 0xe003af17887f038000, 10580, 0x86a97543c210b⟩,
  ⟨0x7e07e381d9, 0x6403af17887f038000, 10676, 0x86a97430cb521⟩,
  ⟨0x7e07e381cb, 0x2c03af17887f038000, 10811, 0x86a97310cb542⟩,
  ⟨0x7e07e381c7, 0x1c03af17887f038000, 10934, 0x86a97210cb543⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x16d 27 21 1 [7, 56, 7, 56, 56, 7]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨27, 0x16d, 21⟩ 1 [7, 56, 7, 56, 56, 7] :=
  nodeCovered_of_slice ok009

end IndependentCoreHeavy0060
