import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0011

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves017 : List LeafMove := [
  ⟨0x7e07e383f8, 0xe0078717887f038000, 10921, 0x9738654bca210⟩,
  ⟨0x7e07e383f1, 0xc4078717887f038000, 9693, 0x8697b5430ca21⟩,
  ⟨0x7e07e383d9, 0x64078717887f038000, 10199, 0x86973b04ca215⟩,
  ⟨0x7e07e383d3, 0x4c078717887f038000, 10264, 0x86974310b5a2c⟩,
  ⟨0x7e07e383cb, 0x2c078717887f038000, 7446, 0x86397b10c254a⟩,
  ⟨0x7e07e383c7, 0x1c078717887f038000, 9984, 0x97862103ba54c⟩,
]

private theorem ok017 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 56, 15]
      moves017 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node017 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 56, 15] :=
  nodeCovered_of_slice ok017

private def moves018 : List LeafMove := [
  ⟨0x7e07e382fc, 0xf0058717887f038000, 10802, 0x97386c54a210b⟩,
  ⟨0x7e07e382f9, 0xe4058717887f038000, 12310, 0x39786054c1ba2⟩,
  ⟨0x7e07e382f5, 0xd4058717887f038000, 9852, 0x8697354c01b2a⟩,
  ⟨0x7e07e382f3, 0xcc058717887f038000, 10713, 0x978631054cba2⟩,
  ⟨0x7e07e382dd, 0x74058717887f038000, 10665, 0x97863c04ab215⟩,
  ⟨0x7e07e382db, 0x6c058717887f038000, 12306, 0x39786104c5ab2⟩,
  ⟨0x7e07e382d7, 0x5c058717887f038000, 10264, 0x86973410c5a2b⟩,
  ⟨0x7e07e382cf, 0x3c058717887f038000, 7446, 0x86397c10b254a⟩,
]

private theorem ok018 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 56, 11]
      moves018 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node018 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 56, 11] :=
  nodeCovered_of_slice ok018

private def moves019 : List LeafMove := [
  ⟨0x7e07e381f9, 0xe4038717887f038000, 9984, 0x86975430cb21a⟩,
  ⟨0x7e07e381db, 0x6c038717887f038000, 10294, 0x97861043c25ba⟩,
  ⟨0x7e07e381cf, 0x3c038717887f038000, 9984, 0x97862103ca54b⟩,
]

private theorem ok019 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 56, 7]
      moves019 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node019 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 56, 7] :=
  nodeCovered_of_slice ok019

private def moves021 : List LeafMove := [
  ⟨0x7e07e1be38, 0xe01c0377887f038000, 10201, 0x439786a510cb2⟩,
  ⟨0x7e07e1be2c, 0xb01c0377887f038000, 10890, 0x973864a5b10c2⟩,
  ⟨0x7e07e1be29, 0xa41c0377887f038000, 12313, 0x39786504a1bc2⟩,
  ⟨0x7e07e1be25, 0x941c0377887f038000, 9852, 0x8697543a02c1b⟩,
  ⟨0x7e07e1be23, 0x8c1c0377887f038000, 10713, 0x978651043acb2⟩,
  ⟨0x7e07e1be1c, 0x701c0377887f038000, 10852, 0x978643abc2510⟩,
  ⟨0x7e07e1be19, 0x641c0377887f038000, 10040, 0x4397860ab51c2⟩,
  ⟨0x7e07e1be0d, 0x341c0377887f038000, 10665, 0x97863a04bc125⟩,
  ⟨0x7e07e1be0b, 0x2c1c0377887f038000, 12306, 0x39786104a5bc2⟩,
  ⟨0x7e07e1be07, 0x1c1c0377887f038000, 10294, 0x97861043a25cb⟩,
]

private theorem ok021 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 27, 56]
      moves021 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node021 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 27, 56] :=
  nodeCovered_of_slice ok021

private def moves022 : List LeafMove := [
  ⟨0x7e07e1bb38, 0xe0160377887f038000, 10890, 0x973864a5c10b2⟩,
  ⟨0x7e07e1bb34, 0xd0160377887f038000, 10171, 0x8697a5243cb10⟩,
  ⟨0x7e07e1bb31, 0xc4160377887f038000, 9853, 0x8697543a02b1c⟩,
  ⟨0x7e07e1bb2c, 0xb0160377887f038000, 7271, 0x3869752acb410⟩,
  ⟨0x7e07e1bb29, 0xa4160377887f038000, 10173, 0x86973a05cb412⟩,
  ⟨0x7e07e1bb25, 0x94160377887f038000, 12723, 0x8976a5230cb41⟩,
  ⟨0x7e07e1bb23, 0x8c160377887f038000, 10310, 0x86975310a2b4c⟩,
  ⟨0x7e07e1bb1c, 0x70160377887f038000, 10753, 0x97863a42cb105⟩,
  ⟨0x7e07e1bb19, 0x64160377887f038000, 10011, 0x86973a40c152b⟩,
  ⟨0x7e07e1bb15, 0x54160377887f038000, 10309, 0x97862043a5b1c⟩,
  ⟨0x7e07e1bb13, 0x4c160377887f038000, 10461, 0x86974103ab52c⟩,
  ⟨0x7e07e1bb0d, 0x34160377887f038000, 7616, 0x863970a2c41b5⟩,
  ⟨0x7e07e1bb0b, 0x2c160377887f038000, 7410, 0x86397a10c452b⟩,
  ⟨0x7e07e1bb07, 0x1c160377887f038000, 9852, 0x9786210a35b4c⟩,
]

private theorem ok022 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 27, 44]
      moves022 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node022 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 27, 44] :=
  nodeCovered_of_slice ok022

private def moves023 : List LeafMove := [
  ⟨0x7e07e1ba78, 0xe0148377887f038000, 12313, 0x39786504a1cb2⟩,
  ⟨0x7e07e1ba74, 0xd0148377887f038000, 9853, 0x8697534a02c1b⟩,
  ⟨0x7e07e1ba72, 0xc8148377887f038000, 10712, 0x978651043acb2⟩,
  ⟨0x7e07e1ba71, 0xc4148377887f038000, 7065, 0x9786543a1cb2⟩,
  ⟨0x7e07e1ba6c, 0xb0148377887f038000, 10173, 0x86973a05bc412⟩,
  ⟨0x7e07e1ba6a, 0xa8148377887f038000, 12311, 0x39786510a4cb2⟩,
  ⟨0x7e07e1ba69, 0xa4148377887f038000, 4467, 0x397865a14cb2⟩,
  ⟨0x7e07e1ba66, 0x98148377887f038000, 10309, 0x86975301a2c4b⟩,
  ⟨0x7e07e1ba65, 0x94148377887f038000, 7616, 0x970863a5b14c2⟩,
  ⟨0x7e07e1ba63, 0x8c148377887f038000, 7064, 0x9786513a4bc2⟩,
  ⟨0x7e07e1ba5c, 0x70148377887f038000, 10666, 0x97863a04cb125⟩,
  ⟨0x7e07e1ba5a, 0x68148377887f038000, 12307, 0x39786014a5bc2⟩,
  ⟨0x7e07e1ba59, 0x64148377887f038000, 4497, 0x397864a5b1c2⟩,
  ⟨0x7e07e1ba56, 0x58148377887f038000, 10766, 0x97864130a25cb⟩,
  ⟨0x7e07e1ba55, 0x54148377887f038000, 7406, 0x97086a431bc25⟩,
  ⟨0x7e07e1ba53, 0x4c148377887f038000, 7062, 0x9786134a5bc2⟩,
  ⟨0x7e07e1ba4e, 0x38148377887f038000, 7406, 0x86397a014cb52⟩,
  ⟨0x7e07e1ba4d, 0x34148377887f038000, 12845, 0x897630acb5241⟩,
  ⟨0x7e07e1ba4b, 0x2c148377887f038000, 4495, 0x397861a5b4c2⟩,
  ⟨0x7e07e1ba47, 0x1c148377887f038000, 10665, 0x86970a31cb452⟩,
]

private theorem ok023 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 27, 41]
      moves023 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node023 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 27, 41] :=
  nodeCovered_of_slice ok023

private def moves024 : List LeafMove := [
  ⟨0x7e07e1b978, 0xe0128377887f038000, 9852, 0x8697543a02b1c⟩,
  ⟨0x7e07e1b96c, 0xb0128377887f038000, 12723, 0x8976a5230bc41⟩,
  ⟨0x7e07e1b96a, 0xa8128377887f038000, 10309, 0x86975310a2b4c⟩,
  ⟨0x7e07e1b969, 0xa4128377887f038000, 7616, 0x970863a5c14b2⟩,
  ⟨0x7e07e1b966, 0x98128377887f038000, 10171, 0x9786a2510cb43⟩,
  ⟨0x7e07e1b965, 0x94128377887f038000, 7271, 0x978625acb143⟩,
  ⟨0x7e07e1b963, 0x8c128377887f038000, 10753, 0x86970a15cb432⟩,
  ⟨0x7e07e1b95c, 0x70128377887f038000, 10310, 0x97862043a5b1c⟩,
  ⟨0x7e07e1b95a, 0x68128377887f038000, 10461, 0x97861430ab25c⟩,
  ⟨0x7e07e1b959, 0x64128377887f038000, 7410, 0x97086a43c125b⟩,
  ⟨0x7e07e1b94e, 0x38128377887f038000, 9853, 0x9786210a35b4c⟩,
  ⟨0x7e07e1b94d, 0x34128377887f038000, 10173, 0x97860a32cb145⟩,
  ⟨0x7e07e1b94b, 0x2c128377887f038000, 10011, 0x97860a13c425b⟩,
  ⟨0x7e07e1b947, 0x1c128377887f038000, 10890, 0x860971a2c43b5⟩,
]

private theorem ok024 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 27, 37]
      moves024 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node024 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 27, 37] :=
  nodeCovered_of_slice ok024

private def moves025 : List LeafMove := [
  ⟨0x7e07e1b8f8, 0xe0118377887f038000, 10713, 0x978651043abc2⟩,
  ⟨0x7e07e1b8ec, 0xb0118377887f038000, 10310, 0x86975310a2c4b⟩,
  ⟨0x7e07e1b8e9, 0xa4118377887f038000, 7064, 0x9786513a4cb2⟩,
  ⟨0x7e07e1b8e5, 0x94118377887f038000, 10753, 0x86970a15bc432⟩,
  ⟨0x7e07e1b8e3, 0x8c118377887f038000, 4500, 0x1097865a4cb32⟩,
  ⟨0x7e07e1b8dc, 0x70118377887f038000, 10854, 0x97864310a25cb⟩,
  ⟨0x7e07e1b8d9, 0x64118377887f038000, 7063, 0x9786143a5bc2⟩,
  ⟨0x7e07e1b8cd, 0x34118377887f038000, 10666, 0x86970a31bc452⟩,
  ⟨0x7e07e1b8cb, 0x2c118377887f038000, 4494, 0x1970863a5b4c2⟩,
  ⟨0x7e07e1b8c7, 0x1c118377887f038000, 10852, 0x869710acb5243⟩,
]

private theorem ok025 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 27, 35]
      moves025 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node025 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 27, 35] :=
  nodeCovered_of_slice ok025

end IndependentCoreHeavy0011
