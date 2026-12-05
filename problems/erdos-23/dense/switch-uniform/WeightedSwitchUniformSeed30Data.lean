import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH59Seed01
def weights : List ℕ := [4,2,2,2,2,2,1,1]
def gain (i : Fin 8) : ℕ := weights.get i
def entries0 : List (Entry 8) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 7)⟩,
⟨6,.initial (.triangle 0 2 3)⟩,
⟨7,.initial (.triangle 0 2 4)⟩,
⟨8,.initial (.triangle 0 2 5)⟩,
⟨9,.initial (.triangle 0 2 7)⟩,
⟨10,.initial (.triangle 0 3 4)⟩,
⟨11,.initial (.triangle 0 3 5)⟩,
⟨12,.initial (.triangle 0 3 6)⟩,
⟨13,.initial (.triangle 0 3 7)⟩,
⟨14,.initial (.triangle 0 4 5)⟩,
⟨15,.initial (.triangle 0 4 6)⟩,
⟨16,.initial (.triangle 0 4 7)⟩
]
def entries1 : List (Entry 8) := [
⟨17,.initial (.triangle 0 5 6)⟩,
⟨18,.initial (.triangle 0 5 7)⟩,
⟨19,.initial (.triangle 1 2 3)⟩,
⟨20,.initial (.triangle 1 2 4)⟩,
⟨21,.initial (.triangle 1 2 5)⟩,
⟨22,.initial (.triangle 1 2 6)⟩,
⟨23,.initial (.triangle 1 3 4)⟩,
⟨24,.initial (.triangle 1 3 5)⟩,
⟨25,.initial (.triangle 1 3 6)⟩,
⟨26,.initial (.triangle 1 3 7)⟩,
⟨27,.initial (.triangle 1 4 5)⟩,
⟨28,.initial (.triangle 1 4 7)⟩,
⟨29,.initial (.triangle 1 5 6)⟩,
⟨30,.initial (.triangle 1 5 7)⟩,
⟨31,.initial (.triangle 2 3 4)⟩,
⟨32,.initial (.triangle 2 3 5)⟩
]
def entries2 : List (Entry 8) := [
⟨33,.initial (.triangle 2 3 7)⟩,
⟨34,.initial (.triangle 2 4 5)⟩,
⟨35,.initial (.triangle 2 4 7)⟩,
⟨36,.initial (.triangle 2 5 7)⟩,
⟨37,.initial (.triangle 3 4 5)⟩,
⟨38,.initial (.triangle 3 4 7)⟩,
⟨39,.initial (.triangle 3 5 7)⟩,
⟨40,.initial (.triangle 4 5 7)⟩,
⟨41,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨42,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨43,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨44,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨45,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨46,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨47,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨48,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩
]
def entries3 : List (Entry 8) := [
⟨49,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨50,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨51,.initial (.switch [0,2,7] [(0,2),(0,7),(2,7)])⟩,
⟨52,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨53,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨54,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨55,.initial (.switch [0,3,7] [(0,3),(0,7),(3,7)])⟩,
⟨56,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨57,.initial (.switch [0,4,7] [(0,4),(0,7),(4,7)])⟩,
⟨58,.initial (.switch [0,5,6] [(0,5),(0,6),(5,6)])⟩,
⟨59,.initial (.switch [0,5,7] [(0,5),(0,7),(5,7)])⟩,
⟨60,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨61,.initial (.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨62,.initial (.switch [1,2,3,7] [(1,2),(1,3),(1,7),(2,3),(2,7),(3,7)])⟩,
⟨63,.initial (.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨64,.initial (.switch [1,2,4,7] [(1,2),(1,4),(1,7),(2,4),(2,7),(4,7)])⟩
]
def entries4 : List (Entry 8) := [
⟨65,.initial (.switch [1,2,5,7] [(1,2),(1,5),(1,7),(2,5),(2,7),(5,7)])⟩,
⟨66,.initial (.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)])⟩,
⟨67,.initial (.switch [1,3,4,7] [(1,3),(1,4),(1,7),(3,4),(3,7),(4,7)])⟩,
⟨68,.initial (.switch [1,3,5,7] [(1,3),(1,5),(1,7),(3,5),(3,7),(5,7)])⟩,
⟨69,.initial (.switch [1,4,5,7] [(1,4),(1,5),(1,7),(4,5),(4,7),(5,7)])⟩,
⟨70,.initial (.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨71,.initial (.switch [2,3,4,7] [(2,3),(2,4),(2,7),(3,4),(3,7),(4,7)])⟩,
⟨72,.initial (.switch [2,3,5,7] [(2,3),(2,5),(2,7),(3,5),(3,7),(5,7)])⟩,
⟨73,.initial (.switch [2,4,5,7] [(2,4),(2,5),(2,7),(4,5),(4,7),(5,7)])⟩,
⟨74,.initial (.switch [3,4,5,6] [(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨75,.derived ⟨138,0⟩ [.unit 46 23 true,.unit 55 55 true,.unit 42 19 true,.conflict 26]⟩,
⟨76,.derived ⟨140,0⟩ [.unit 55 55 true,.unit 51 39 true,.unit 47 35 true,.conflict 33]⟩,
⟨77,.derived ⟨0,46⟩ [.unit 11 53 false,.unit 2 19 false,.unit 4 21 false,.unit 8 37 false,.unit 6 35 false,.unit 1 18 false,.conflict 61]⟩,
⟨78,.derived ⟨164,0⟩ [.unit 59 87 true,.unit 51 39 true,.unit 49 37 true,.conflict 36]⟩,
⟨79,.derived ⟨168,0⟩ [.unit 59 87 true,.unit 55 55 true,.unit 53 53 true,.conflict 39]⟩,
⟨80,.derived ⟨0,166⟩ [.unit 4 21 false,.unit 5 23 false,.unit 18 87 false,.unit 9 39 false,.unit 8 37 false,.unit 1 18 false,.conflict 65]⟩
]
def entries5 : List (Entry 8) := [
⟨81,.derived ⟨74,0⟩ [.unit 45 22 true,.unit 42 19 true,.unit 54 54 true,.conflict 25]⟩,
⟨82,.derived ⟨0,172⟩ [.unit 11 53 false,.unit 18 87 false,.unit 13 55 false,.unit 9 39 false,.unit 8 37 false,.unit 6 35 false,.conflict 72]⟩,
⟨83,.derived ⟨70,0⟩ [.unit 45 22 true,.unit 41 18 true,.unit 50 38 true,.conflict 22]⟩,
⟨84,.derived ⟨66,128⟩ [.unit 45 22 true,.unit 81 3 true,.unit 83 2 true,.unit 82 5 false,.unit 58 86 true,.unit 44 21 true,.conflict 29]⟩,
⟨85,.derived ⟨162,0⟩ [.unit 59 87 true,.unit 46 23 true,.unit 44 21 true,.conflict 30]⟩,
⟨86,.derived ⟨2361219270231849959424,26⟩ [.unit 2 19 false,.unit 3 20 false,.unit 10 52 false,.conflict 67]⟩,
⟨87,.derived ⟨52,0⟩ [.unit 49 37 true,.unit 48 36 true,.unit 56 69 true,.conflict 34]⟩,
⟨88,.derived ⟨0,154⟩ [.unit 13 55 false,.unit 16 71 false,.unit 5 23 false,.conflict 86]⟩,
⟨89,.derived ⟨38,0⟩ [.unit 49 37 true,.unit 44 21 true,.unit 41 18 true,.conflict 21]⟩,
⟨90,.derived ⟨36,128⟩ [.unit 49 37 true,.unit 87 4 true,.unit 89 1 true,.unit 88 3 false,.unit 53 53 true,.unit 47 35 true,.conflict 32]⟩,
⟨91,.derived ⟨0,178⟩ [.unit 4 21 false,.unit 5 23 false,.unit 18 87 false,.unit 16 71 false,.unit 14 69 false,.unit 3 20 false,.conflict 69]⟩,
⟨92,.derived ⟨28,0⟩ [.unit 47 35 true,.unit 48 36 true,.unit 52 52 true,.conflict 31]⟩,
⟨93,.derived ⟨12,128⟩ [.unit 90 5 true,.unit 47 35 true,.unit 92 4 true,.unit 91 1 false,.unit 41 18 true,.unit 42 19 true,.conflict 19]⟩,
⟨94,.derived ⟨0,120⟩ [.unit 12 54 false,.unit 17 86 false,.unit 11 53 false,.unit 14 69 false,.unit 15 70 false,.unit 10 52 false,.conflict 74]⟩,
⟨95,.derived ⟨6,128⟩ [.unit 93 3 true,.unit 90 5 true,.unit 84 6 true,.unit 41 18 true,.unit 94 4 false,.unit 48 36 true,.unit 43 20 true,.conflict 20]⟩,
⟨96,.derived ⟨4,128⟩ [.unit 90 5 true,.unit 18 87 false,.unit 93 3 true,.unit 13 55 false,.unit 11 53 false,.unit 95 1 true,.unit 5 23 false,.unit 4 21 false,.unit 2 19 false,.conflict 68]⟩
]
def entries6 : List (Entry 8) := [
⟨97,.derived ⟨0,138⟩ [.unit 96 2 true,.unit 1 18 false,.unit 5 23 false,.unit 9 39 false,.unit 13 55 false,.unit 6 35 false,.unit 2 19 false,.conflict 62]⟩,
⟨98,.derived ⟨56,0⟩ [.unit 53 53 true,.unit 52 52 true,.unit 56 69 true,.conflict 37]⟩,
⟨99,.derived ⟨0,130⟩ [.unit 96 2 true,.unit 9 39 false,.unit 5 23 false,.unit 80 5 false,.unit 1 18 false,.unit 97 3 false,.unit 98 4 true,.unit 7 36 false,.unit 3 20 false,.unit 64 71 true,.conflict 16]⟩,
⟨100,.derived ⟨42,0⟩ [.unit 42 19 true,.unit 44 21 true,.unit 53 53 true,.conflict 24]⟩,
⟨101,.derived ⟨0,176⟩ [.unit 96 2 true,.unit 8 37 false,.unit 18 87 false,.unit 9 39 false,.unit 16 71 false,.unit 14 69 false,.unit 7 36 false,.conflict 73]⟩,
⟨102,.derived ⟨8,128⟩ [.unit 99 1 false,.unit 42 19 true,.unit 100 5 true,.unit 101 4 false,.unit 52 52 true,.unit 43 20 true,.conflict 23]⟩,
⟨103,.derived ⟨16,128⟩ [.unit 99 1 false,.unit 96 2 true,.unit 102 3 true,.unit 82 5 false,.unit 44 21 true,.unit 56 69 true,.unit 43 20 true,.conflict 27]⟩,
⟨104,.derived ⟨0,132⟩ [.unit 9 39 false,.unit 102 3 true,.unit 13 55 false,.unit 6 35 false,.unit 103 4 true,.unit 16 71 false,.unit 7 36 false,.unit 10 52 false,.conflict 71]⟩,
⟨105,.derived ⟨0,128⟩ [.unit 96 2 true,.conflict 104]⟩,
⟨106,.derived ⟨0,60⟩ [.unit 6 35 false,.unit 7 36 false,.unit 10 52 false,.unit 8 37 false,.unit 11 53 false,.unit 14 69 false,.conflict 70]⟩,
⟨107,.derived ⟨0,28⟩ [.unit 105 7 false,.unit 10 52 false,.unit 7 36 false,.unit 6 35 false,.unit 106 5 false,.unit 85 1 true,.unit 1 18 false,.unit 3 20 false,.unit 60 19 true,.conflict 2]⟩,
⟨108,.derived ⟨0,24⟩ [.unit 105 7 false,.unit 10 52 false,.unit 107 2 false,.unit 78 5 true,.unit 11 53 false,.unit 14 69 false,.unit 94 6 false,.unit 83 1 true,.unit 4 21 false,.unit 3 20 false,.unit 2 19 false,.conflict 66]⟩,
⟨109,.derived ⟨0,16⟩ [.unit 105 7 false,.unit 108 3 false,.unit 75 1 true,.unit 76 2 true,.unit 79 5 true,.unit 4 21 false,.unit 1 18 false,.unit 3 20 false,.unit 7 36 false,.unit 8 37 false,.unit 14 69 false,.conflict 63]⟩,
⟨110,.derived ⟨2361183241434822606848,0⟩ [.unit 109 4 false,.unit 105 7 false,.conflict 57]⟩,
⟨111,.derived ⟨8,0⟩ [.unit 105 7 false,.unit 109 4 false,.unit 110 71 true,.unit 55 55 true,.unit 52 52 true,.conflict 38]⟩,
⟨112,.derived ⟨32,0⟩ [.unit 105 7 false,.unit 109 4 false,.unit 110 71 true,.unit 59 87 true,.unit 56 69 true,.conflict 40]⟩
]
def entries7 : List (Entry 8) := [
⟨113,.derived ⟨2,0⟩ [.unit 105 7 false,.unit 109 4 false,.unit 110 71 true,.unit 46 23 true,.unit 43 20 true,.conflict 28]⟩,
⟨114,.derived ⟨0,4⟩ [.unit 113 1 true,.unit 111 3 true,.unit 112 5 true,.conflict 77]⟩,
⟨115,.derived ⟨549755813888,0⟩ [.unit 114 2 false,.unit 105 7 false,.conflict 51]⟩,
⟨116,.derived ⟨68719476736,0⟩ [.unit 114 2 false,.unit 109 4 false,.conflict 48]⟩,
⟨117,.derived ⟨0,0⟩ [.unit 116 36 true,.unit 115 39 true,.unit 110 71 true,.conflict 35]⟩
]
def tree : Tree 8 := (.split 65 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.bucket entries3))) (.split 97 (.split 81 (.bucket entries4) (.bucket entries5)) (.split 113 (.bucket entries6) (.bucket entries7))))
theorem checked0 : entries0.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked5 : entries5.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked6 : entries6.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked7 : entries7.all (tree.checkEntry gain 7) = true := by decide +kernel
end UniformD91AllH59Seed01
end Erdos23SwitchSat
