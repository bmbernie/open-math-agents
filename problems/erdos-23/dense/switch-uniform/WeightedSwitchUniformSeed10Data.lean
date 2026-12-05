import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH58Seed07
def weights : List ℕ := [4,3,3,3,1,1,1,1]
def gain (i : Fin 8) : ℕ := weights.get i
def entries0 : List (Entry 8) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 6)⟩,
⟨6,.initial (.triangle 0 1 7)⟩,
⟨7,.initial (.triangle 0 2 3)⟩,
⟨8,.initial (.triangle 0 2 4)⟩,
⟨9,.initial (.triangle 0 2 5)⟩,
⟨10,.initial (.triangle 0 2 6)⟩,
⟨11,.initial (.triangle 0 2 7)⟩,
⟨12,.initial (.triangle 0 3 4)⟩,
⟨13,.initial (.triangle 0 3 6)⟩,
⟨14,.initial (.triangle 0 3 7)⟩,
⟨15,.initial (.triangle 0 4 7)⟩,
⟨16,.initial (.triangle 0 5 6)⟩
]
def entries1 : List (Entry 8) := [
⟨17,.initial (.triangle 0 5 7)⟩,
⟨18,.initial (.triangle 0 6 7)⟩,
⟨19,.initial (.triangle 1 2 3)⟩,
⟨20,.initial (.triangle 1 2 4)⟩,
⟨21,.initial (.triangle 1 2 6)⟩,
⟨22,.initial (.triangle 1 2 7)⟩,
⟨23,.initial (.triangle 1 3 4)⟩,
⟨24,.initial (.triangle 1 3 5)⟩,
⟨25,.initial (.triangle 1 3 6)⟩,
⟨26,.initial (.triangle 1 3 7)⟩,
⟨27,.initial (.triangle 1 4 7)⟩,
⟨28,.initial (.triangle 2 3 4)⟩,
⟨29,.initial (.triangle 2 3 5)⟩,
⟨30,.initial (.triangle 2 3 6)⟩,
⟨31,.initial (.triangle 2 3 7)⟩,
⟨32,.initial (.triangle 3 5 6)⟩
]
def entries2 : List (Entry 8) := [
⟨33,.initial (.triangle 3 5 7)⟩,
⟨34,.initial (.triangle 3 6 7)⟩,
⟨35,.initial (.triangle 4 6 7)⟩,
⟨36,.initial (.triangle 5 6 7)⟩,
⟨37,.initial (.switch [0,1,2] [(0,1),(0,2)])⟩,
⟨38,.initial (.switch [0,1,2] [(0,1),(1,2)])⟩,
⟨39,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨40,.initial (.switch [0,1,3] [(0,1),(0,3)])⟩,
⟨41,.initial (.switch [0,1,3] [(0,1),(1,3)])⟩,
⟨42,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨43,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨44,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨45,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨46,.initial (.switch [0,2,3] [(0,2),(0,3)])⟩,
⟨47,.initial (.switch [0,2,3] [(0,2),(2,3)])⟩,
⟨48,.initial (.switch [0,2,3] [(0,3),(2,3)])⟩
]
def entries3 : List (Entry 8) := [
⟨49,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨50,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨51,.initial (.switch [0,2,7] [(0,2),(0,7),(2,7)])⟩,
⟨52,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨53,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨54,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨55,.initial (.switch [0,3,7] [(0,3),(0,7),(3,7)])⟩,
⟨56,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨57,.initial (.switch [1,2,3,7] [(1,2),(1,3),(1,7),(2,3),(2,7)])⟩,
⟨58,.initial (.switch [1,2,4,6] [(1,2),(1,4),(1,6),(2,4),(2,6),(4,6)])⟩,
⟨59,.initial (.switch [1,2,5,6] [(1,2),(1,5),(1,6),(2,5),(2,6),(5,6)])⟩,
⟨60,.initial (.switch [1,2,5,7] [(1,2),(1,5),(1,7),(2,5),(2,7),(5,7)])⟩,
⟨61,.initial (.switch [1,2,6,7] [(1,2),(1,6),(1,7),(2,6),(2,7),(6,7)])⟩,
⟨62,.initial (.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)])⟩,
⟨63,.initial (.switch [1,3,4,7] [(1,3),(1,4),(1,7),(3,4),(3,7),(4,7)])⟩,
⟨64,.initial (.switch [1,3,6,7] [(1,3),(1,6),(1,7),(3,6),(3,7),(6,7)])⟩
]
def entries4 : List (Entry 8) := [
⟨65,.initial (.switch [2,3,4,6] [(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)])⟩,
⟨66,.initial (.switch [2,3,4,7] [(2,3),(2,4),(2,7),(3,4),(3,7),(4,7)])⟩,
⟨67,.initial (.switch [2,3,6,7] [(2,3),(2,6),(2,7),(3,6),(3,7),(6,7)])⟩,
⟨68,.derived ⟨4503599627370496,34361311232⟩ [.unit 19 18 false,.unit 38 1 true,.unit 3 4 false,.unit 2 3 false,.conflict 52]⟩,
⟨69,.derived ⟨4503668346847232,34360786944⟩ [.unit 68 19 false,.unit 41 1 true,.unit 42 3 true,.unit 3 4 false,.unit 7 2 false,.conflict 49]⟩,
⟨70,.derived ⟨9007199254740992,171799216128⟩ [.unit 19 18 false,.unit 38 1 true,.unit 39 2 true,.unit 2 3 false,.unit 9 5 false,.conflict 53]⟩,
⟨71,.derived ⟨549764726784,36028797018963968⟩ [.unit 41 1 true,.unit 42 3 true,.unit 14 7 false,.unit 51 2 true,.unit 1 18 false,.unit 7 35 false,.conflict 57]⟩,
⟨72,.derived ⟨8388608,36028797019488264⟩ [.unit 2 1 false,.unit 14 7 false,.conflict 45]⟩,
⟨73,.derived ⟨36028797018963968,10141204804187018453442808512512⟩ [.unit 35 70 false,.unit 19 18 false,.unit 38 1 true,.unit 2 3 false,.unit 55 7 true,.unit 15 4 false,.unit 18 6 false,.unit 52 52 true,.unit 54 54 true,.unit 23 20 false,.unit 28 36 false,.unit 25 22 false,.unit 30 38 false,.conflict 58]⟩,
⟨74,.derived ⟨0,4503599627894792⟩ [.unit 2 1 false,.unit 12 4 false,.unit 23 20 false,.conflict 43]⟩,
⟨75,.derived ⟨34360262656,0⟩ [.unit 41 1 true,.unit 47 2 true,.unit 56 18 true,.conflict 1]⟩,
⟨76,.derived ⟨524288,4503599627370496⟩ [.unit 42 3 true,.unit 75 35 true,.unit 7 2 false,.unit 12 4 false,.unit 28 36 false,.conflict 49]⟩,
⟨77,.derived ⟨524288,8388608⟩ [.unit 42 3 true,.unit 75 35 true,.unit 7 2 false,.unit 39 18 true,.unit 41 1 true,.unit 22 39 false,.unit 6 7 false,.conflict 51]⟩,
⟨78,.derived ⟨2361219270231842095104,0⟩ [.unit 42 3 true,.unit 75 35 true,.unit 7 2 false,.unit 39 18 true,.unit 76 52 false,.unit 77 23 false,.unit 63 20 true,.unit 20 36 false,.conflict 69]⟩,
⟨79,.derived ⟨4,524288⟩ [.unit 37 1 true,.unit 46 3 true,.conflict 2]⟩,
⟨80,.derived ⟨2,549755813892⟩ [.unit 38 18 true,.unit 11 7 false,.unit 22 23 false,.conflict 45]⟩
]
def entries5 : List (Entry 8) := [
⟨81,.derived ⟨2361219270231841570816,8⟩ [.unit 78 19 true,.unit 79 2 true,.unit 2 1 false,.unit 74 52 false,.unit 7 35 false,.unit 38 18 true,.unit 80 39 false,.unit 66 36 true,.unit 8 4 false,.unit 20 20 false,.conflict 43]⟩,
⟨82,.derived ⟨2361219270231841570816,10141359544330745884507988033536⟩ [.unit 36 86 false,.unit 78 19 true,.unit 79 2 true,.unit 81 3 false,.unit 40 1 true,.unit 48 35 true,.unit 55 7 true,.unit 1 18 false,.unit 17 5 false,.unit 18 6 false,.unit 53 53 true,.unit 54 54 true,.unit 24 21 false,.unit 29 37 false,.unit 25 22 false,.unit 30 38 false,.conflict 59]⟩,
⟨83,.derived ⟨77371252482357864945418240,36028797019488256⟩ [.unit 26 23 false,.unit 79 2 true,.unit 72 3 false,.unit 40 1 true,.unit 48 35 true,.unit 53 5 true,.unit 54 6 true,.unit 1 18 false,.unit 70 37 false,.unit 4 21 false,.unit 5 22 false,.unit 10 38 false,.conflict 59]⟩,
⟨84,.derived ⟨77371252482357864945418240,36028797018963968⟩ [.unit 83 19 false,.unit 75 35 true,.unit 77 23 false,.unit 31 39 false,.conflict 71]⟩,
⟨85,.derived ⟨524288,36028797018963968⟩ [.unit 75 35 true,.unit 77 23 false,.unit 31 39 false,.conflict 71]⟩,
⟨86,.derived ⟨27021597764222976,36028797018963968⟩ [.unit 85 19 true,.unit 26 23 false,.unit 72 3 false,.unit 54 6 true,.unit 84 86 true,.unit 53 5 true,.conflict 16]⟩,
⟨87,.derived ⟨54043195528445960,10141204801825835211973625643008⟩ [.unit 55 7 true,.unit 54 6 true,.conflict 18]⟩,
⟨88,.derived ⟨54043195528445952,10141204801825835211973626167360⟩ [.unit 18 7 false,.unit 87 3 true,.unit 81 71 true,.unit 35 70 false,.unit 79 2 true,.unit 2 1 false,.unit 74 52 false,.unit 73 35 false,.unit 10 38 false,.unit 45 23 true,.unit 65 36 true,.unit 27 20 false,.unit 8 4 false,.conflict 43]⟩,
⟨89,.derived ⟨54043195528445952,10141204801825835211973625643072⟩ [.unit 87 3 true,.unit 81 71 true,.unit 35 70 false,.unit 88 19 false,.unit 41 1 true,.unit 75 35 true,.unit 76 52 false,.unit 5 22 false,.unit 7 2 false,.unit 62 20 true,.unit 39 18 true,.unit 20 36 false,.conflict 69]⟩,
⟨90,.derived ⟨1180609635115921309760,8⟩ [.unit 75 35 true,.unit 76 52 false,.unit 7 2 false,.unit 39 18 true,.unit 50 38 true,.unit 21 22 false,.unit 62 20 true,.unit 20 36 false,.conflict 69]⟩,
⟨91,.derived ⟨54043195528445952,10141204801825835211973625643008⟩ [.unit 87 3 true,.unit 81 71 true,.unit 35 70 false,.unit 89 6 false,.unit 90 19 true,.unit 79 2 true,.unit 2 1 false,.unit 74 52 false,.unit 73 35 false,.unit 38 18 true,.unit 44 22 true,.unit 21 38 false,.unit 65 36 true,.unit 8 4 false,.unit 20 20 false,.conflict 43]⟩,
⟨92,.derived ⟨0,18014398510006280⟩ [.unit 13 6 false,.unit 2 1 false,.unit 25 22 false,.conflict 44]⟩,
⟨93,.derived ⟨0,18014398509481992⟩ [.unit 13 6 false,.unit 92 19 false,.unit 75 35 true,.unit 7 2 false,.unit 30 38 false,.conflict 50]⟩,
⟨94,.derived ⟨10141204801825871240770644606976,18014398509481984⟩ [.unit 93 3 false,.unit 40 1 true,.unit 42 19 true,.unit 46 2 true,.unit 48 35 true,.unit 55 7 true,.unit 25 22 false,.unit 1 18 false,.unit 30 38 false,.unit 6 23 false,.unit 11 39 false,.conflict 61]⟩,
⟨95,.derived ⟨10141204801825871240770644606984,0⟩ [.unit 94 54 false,.unit 40 1 true,.unit 46 2 true,.unit 55 7 true,.unit 54 6 true,.unit 1 18 false,.unit 6 23 false,.unit 11 39 false,.unit 5 22 false,.unit 10 38 false,.conflict 61]⟩,
⟨96,.derived ⟨10141204801825871240770644606976,4⟩ [.unit 95 3 true,.unit 94 54 false,.unit 7 35 false,.unit 75 19 true,.unit 2 1 false,.unit 38 18 true,.unit 80 39 false,.unit 67 38 true,.unit 10 6 false,.unit 21 22 false,.conflict 44]⟩
]
def entries6 : List (Entry 8) := [
⟨97,.derived ⟨10141204801825871240770644606976,0⟩ [.unit 94 54 false,.unit 96 2 false,.unit 37 1 true,.unit 39 18 true,.unit 79 19 false,.unit 77 23 false,.unit 64 22 true,.unit 21 38 false,.unit 5 6 false,.conflict 50]⟩,
⟨98,.derived ⟨0,45035996273704960⟩ [.unit 85 19 true,.unit 26 23 false,.unit 72 3 false,.unit 48 35 true,.unit 31 39 false,.unit 79 2 true,.unit 40 1 true,.unit 1 18 false,.unit 33 87 false,.unit 24 21 false,.unit 29 37 false,.conflict 60]⟩,
⟨99,.derived ⟨0,36028797018963968⟩ [.unit 85 19 true,.unit 98 53 false,.unit 26 23 false,.unit 79 2 true,.unit 86 54 true,.unit 72 3 false,.unit 34 103 false,.unit 25 22 false,.unit 40 1 true,.unit 48 35 true,.unit 1 18 false,.unit 31 39 false,.unit 30 38 false,.conflict 61]⟩,
⟨100,.derived ⟨10141204801825835211973625643008,0⟩ [.unit 99 55 false,.conflict 97]⟩,
⟨101,.derived ⟨18014398509481984,0⟩ [.unit 100 103 true,.unit 99 55 false,.conflict 91]⟩,
⟨102,.derived ⟨0,8⟩ [.unit 101 54 true,.conflict 93]⟩,
⟨103,.derived ⟨2,0⟩ [.unit 102 3 false,.conflict 40]⟩,
⟨104,.derived ⟨524288,0⟩ [.unit 102 3 false,.conflict 42]⟩,
⟨105,.derived ⟨4,0⟩ [.unit 102 3 false,.conflict 46]⟩,
⟨106,.derived ⟨34359738368,0⟩ [.unit 102 3 false,.conflict 48]⟩,
⟨107,.derived ⟨128,0⟩ [.unit 102 3 false,.unit 99 55 false,.conflict 55]⟩,
⟨108,.derived ⟨0,262144⟩ [.unit 103 1 true,.unit 105 2 true,.conflict 1]⟩,
⟨109,.derived ⟨0,2361183241434822606848⟩ [.unit 104 19 true,.unit 99 55 false,.unit 100 103 true,.unit 106 35 true,.conflict 73]⟩,
⟨110,.derived ⟨0,4194304⟩ [.unit 104 19 true,.unit 101 54 true,.conflict 25]⟩,
⟨111,.derived ⟨0,274877906944⟩ [.unit 106 35 true,.unit 101 54 true,.conflict 30]⟩,
⟨112,.derived ⟨0,8388608⟩ [.unit 107 7 true,.unit 103 1 true,.conflict 6]⟩
]
def entries7 : List (Entry 8) := [
⟨113,.derived ⟨0,549755813888⟩ [.unit 107 7 true,.unit 105 2 true,.conflict 11]⟩,
⟨114,.derived ⟨0,154742504910672534362390528⟩ [.unit 109 71 false,.unit 99 55 false,.unit 100 103 true,.conflict 82]⟩,
⟨115,.derived ⟨9007199254740992,0⟩ [.unit 102 3 false,.unit 104 19 true,.unit 106 35 true,.unit 103 1 true,.unit 114 87 false,.unit 113 39 false,.unit 108 18 false,.unit 112 23 false,.unit 53 5 true,.unit 70 37 false,.unit 4 21 false,.conflict 60]⟩,
⟨116,.derived ⟨0,77371252455336267181195264⟩ [.unit 115 53 true,.unit 101 54 true,.conflict 32]⟩,
⟨117,.derived ⟨0,2097152⟩ [.unit 115 53 true,.unit 104 19 true,.conflict 24]⟩,
⟨118,.derived ⟨0,137438953472⟩ [.unit 115 53 true,.unit 106 35 true,.conflict 29]⟩,
⟨119,.derived ⟨0,0⟩ [.unit 117 21 false,.unit 116 86 false,.unit 110 22 false,.unit 108 18 false,.unit 111 38 false,.unit 118 37 false,.conflict 59]⟩
]
def tree : Tree 8 := (.split 65 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.bucket entries3))) (.split 97 (.split 81 (.bucket entries4) (.bucket entries5)) (.split 113 (.bucket entries6) (.bucket entries7))))
theorem checked0 : entries0.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked5 : entries5.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked6 : entries6.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked7 : entries7.all (tree.checkEntry gain 8) = true := by decide +kernel
end UniformD9FiveH58Seed07
end Erdos23SwitchSat
