import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0011

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves041 : List LeafMove := [
  ⟨0x7e07e198fc, 0xf0118337887f038000, 10547, 0x86970435c1b2a⟩,
  ⟨0x7e07e198fa, 0xe8118337887f038000, 10320, 0x978601543cab2⟩,
  ⟨0x7e07e198f9, 0xe4118337887f038000, 7066, 0x9786543c1ba2⟩,
  ⟨0x7e07e198ee, 0xb8118337887f038000, 10309, 0x97860153c4a2b⟩,
  ⟨0x7e07e198ed, 0xb4118337887f038000, 7406, 0x97086c532ab14⟩,
  ⟨0x7e07e198eb, 0xac118337887f038000, 7062, 0x9786135c4ab2⟩,
  ⟨0x7e07e198e7, 0x9c118337887f038000, 9979, 0x97860c15b243a⟩,
  ⟨0x7e07e198de, 0x78118337887f038000, 10310, 0x97860143c5b2a⟩,
  ⟨0x7e07e198dd, 0x74118337887f038000, 7410, 0x97086c43a215b⟩,
  ⟨0x7e07e198db, 0x6c118337887f038000, 7063, 0x9786143c5ba2⟩,
  ⟨0x7e07e198cf, 0x3c118337887f038000, 9931, 0x97860c13ab254⟩,
]

private theorem ok041 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 35]
      moves041 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node041 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 35] :=
  nodeCovered_of_slice ok041

private def moves042 : List LeafMove := [
  ⟨0x7e07e197b8, 0xe00f0337887f038000, 10852, 0x978643bca0521⟩,
  ⟨0x7e07e197aa, 0xa80f0337887f038000, 10666, 0x97863b14ac205⟩,
  ⟨0x7e07e197a9, 0xa40f0337887f038000, 10753, 0x97863b40ac215⟩,
  ⟨0x7e07e197a6, 0x980f0337887f038000, 10854, 0x86972143b50ca⟩,
  ⟨0x7e07e197a3, 0x8c0f0337887f038000, 10310, 0x97860143b5c2a⟩,
  ⟨0x7e07e1979a, 0x680f0337887f038000, 4494, 0x4863971b0a2c5⟩,
  ⟨0x7e07e19799, 0x640f0337887f038000, 4500, 0x4386970b2ca15⟩,
  ⟨0x7e07e1978e, 0x380f0337887f038000, 7063, 0x38697421b0ac5⟩,
  ⟨0x7e07e1978b, 0x2c0f0337887f038000, 7064, 0x38697041b2ca5⟩,
  ⟨0x7e07e19787, 0x1c0f0337887f038000, 10713, 0x869704321bac5⟩,
]

private theorem ok042 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 30]
      moves042 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node042 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 30] :=
  nodeCovered_of_slice ok042

private def moves043 : List LeafMove := [
  ⟨0x7e07e196f8, 0xe00d8337887f038000, 10040, 0x4397860bc51a2⟩,
  ⟨0x7e07e196ec, 0xb00d8337887f038000, 10011, 0x86973b40a152c⟩,
  ⟨0x7e07e196ea, 0xa80d8337887f038000, 12307, 0x39786104b5ca2⟩,
  ⟨0x7e07e196e9, 0xa40d8337887f038000, 4497, 0x397864b5c1a2⟩,
  ⟨0x7e07e196e6, 0x980d8337887f038000, 10461, 0x97860431bc25a⟩,
  ⟨0x7e07e196e5, 0x940d8337887f038000, 7410, 0x97086b43a125c⟩,
  ⟨0x7e07e196e3, 0x8c0d8337887f038000, 7063, 0x9786143b5ca2⟩,
  ⟨0x7e07e196dc, 0x700d8337887f038000, 4494, 0x4863970b2c1a5⟩,
  ⟨0x7e07e196da, 0x680d8337887f038000, 10261, 0x86974310bca25⟩,
  ⟨0x7e07e196d9, 0x640d8337887f038000, 10840, 0x9786430bca152⟩,
  ⟨0x7e07e196ce, 0x380d8337887f038000, 7062, 0x38697410b2ca5⟩,
  ⟨0x7e07e196cd, 0x340d8337887f038000, 4495, 0x3086974b2c1a5⟩,
  ⟨0x7e07e196cb, 0x2c0d8337887f038000, 12879, 0x89763041bca52⟩,
  ⟨0x7e07e196c7, 0x1c0d8337887f038000, 12306, 0x8697431b2ca5⟩,
]

private theorem ok043 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 27]
      moves043 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node043 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 27] :=
  nodeCovered_of_slice ok043

private def moves044 : List LeafMove := [
  ⟨0x7e07e196bc, 0xf00d0337887f038000, 10831, 0x978643cba1025⟩,
  ⟨0x7e07e196ba, 0xe80d0337887f038000, 10012, 0x4397861c0a5b2⟩,
  ⟨0x7e07e196b9, 0xe40d0337887f038000, 10012, 0x4397860c1b5a2⟩,
  ⟨0x7e07e196ae, 0xb80d0337887f038000, 10173, 0x86973c14ba520⟩,
  ⟨0x7e07e196ad, 0xb40d0337887f038000, 10173, 0x86973c04ab521⟩,
  ⟨0x7e07e196ab, 0xac0d0337887f038000, 12311, 0x39786410c5ba2⟩,
  ⟨0x7e07e196a7, 0x9c0d0337887f038000, 10035, 0x8697c4310ba52⟩,
  ⟨0x7e07e1969e, 0x780d0337887f038000, 4494, 0x4863971c0a2b5⟩,
  ⟨0x7e07e1969d, 0x740d0337887f038000, 4494, 0x4863970c1b2a5⟩,
  ⟨0x7e07e1969b, 0x6c0d0337887f038000, 10261, 0x86974310cba25⟩,
  ⟨0x7e07e1968f, 0x3c0d0337887f038000, 7061, 0x38697410c2ba5⟩,
]

private theorem ok044 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 26]
      moves044 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node044 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 26] :=
  nodeCovered_of_slice ok044

private def moves045 : List LeafMove := [
  ⟨0x7e07e1967a, 0xe80c8337887f038000, 9980, 0x4397860c15ba2⟩,
  ⟨0x7e07e19679, 0xe40c8337887f038000, 10853, 0x9786430cba521⟩,
  ⟨0x7e07e1966e, 0xb80c8337887f038000, 7271, 0x3869740cba521⟩,
  ⟨0x7e07e1966b, 0xac0c8337887f038000, 4467, 0x397864c15ba2⟩,
  ⟨0x7e07e19667, 0x9c0c8337887f038000, 7638, 0x9708643cba215⟩,
  ⟨0x7e07e1965e, 0x780c8337887f038000, 4500, 0x4386970c2ba15⟩,
  ⟨0x7e07e1965b, 0x6c0c8337887f038000, 10840, 0x9786430cba152⟩,
  ⟨0x7e07e1964f, 0x3c0c8337887f038000, 4466, 0x3086974c21ba5⟩,
]

private theorem ok045 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 25]
      moves045 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node045 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 25] :=
  nodeCovered_of_slice ok045

private def moves046 : List LeafMove := [
  ⟨0x7e07e193f8, 0xe0078337887f038000, 10199, 0x86973b04ac215⟩,
  ⟨0x7e07e193f2, 0xc8078337887f038000, 10263, 0x86974301b5c2a⟩,
  ⟨0x7e07e193f1, 0xc4078337887f038000, 7610, 0x970863b4a21c5⟩,
  ⟨0x7e07e193ea, 0xa8078337887f038000, 7459, 0x86397b102ca54⟩,
  ⟨0x7e07e193e9, 0xa4078337887f038000, 10499, 0x869703bca5421⟩,
  ⟨0x7e07e193e6, 0x98078337887f038000, 10015, 0x97862103b5c4a⟩,
  ⟨0x7e07e193e3, 0x8c078337887f038000, 9931, 0x97860b13ac254⟩,
  ⟨0x7e07e193da, 0x68078337887f038000, 7061, 0x38697410b2ca5⟩,
  ⟨0x7e07e193d9, 0x64078337887f038000, 4466, 0x3086974b21ca5⟩,
  ⟨0x7e07e193d6, 0x58078337887f038000, 10320, 0x869743021bca5⟩,
  ⟨0x7e07e193d3, 0x4c078337887f038000, 12305, 0x8697431b2ca5⟩,
  ⟨0x7e07e193ce, 0x38078337887f038000, 7066, 0x38697021b4ac5⟩,
  ⟨0x7e07e193cb, 0x2c078337887f038000, 4496, 0x3086971b4a2c5⟩,
  ⟨0x7e07e193c7, 0x1c078337887f038000, 12310, 0x8697321b4ac5⟩,
]

private theorem ok046 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 15]
      moves046 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node046 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 15] :=
  nodeCovered_of_slice ok046

private def moves047 : List LeafMove := [
  ⟨0x7e07e193ba, 0xe8070337887f038000, 9931, 0x86973c41ba502⟩,
  ⟨0x7e07e193b9, 0xe4070337887f038000, 9979, 0x86973c40a521b⟩,
  ⟨0x7e07e193b6, 0xd8070337887f038000, 10310, 0x86973421c0a5b⟩,
  ⟨0x7e07e193b3, 0xcc070337887f038000, 10309, 0x86973401c2b5a⟩,
  ⟨0x7e07e193ae, 0xb8070337887f038000, 7410, 0x86397c21b540a⟩,
  ⟨0x7e07e193ab, 0xac070337887f038000, 7406, 0x86397c015ba42⟩,
  ⟨0x7e07e193a7, 0x9c070337887f038000, 10547, 0x97863210c4a5b⟩,
  ⟨0x7e07e1939e, 0x78070337887f038000, 7063, 0x38697421c0ab5⟩,
  ⟨0x7e07e1939b, 0x6c070337887f038000, 7062, 0x38697410c2ba5⟩,
  ⟨0x7e07e19397, 0x5c070337887f038000, 10320, 0x869734021cba5⟩,
  ⟨0x7e07e1938f, 0x3c070337887f038000, 7066, 0x38697021c4ab5⟩,
]

private theorem ok047 :
    verifySharpSliceList 6 7 0x2d 26 22 1 [7, 56, 7, 56, 25, 14]
      moves047 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node047 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x2d, 22⟩ 1 [7, 56, 7, 56, 25, 14] :=
  nodeCovered_of_slice ok047

end IndependentCoreHeavy0011
