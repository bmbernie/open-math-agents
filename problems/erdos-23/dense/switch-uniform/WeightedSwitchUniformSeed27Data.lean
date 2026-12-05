import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH58Seed05
def weights : List ℕ := [5,2,2,2,2,2,1,1,1]
def gain (i : Fin 9) : ℕ := weights.get i
def entries0 : List (Entry 9) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 6)⟩,
⟨6,.initial (.triangle 0 1 8)⟩,
⟨7,.initial (.triangle 0 2 3)⟩,
⟨8,.initial (.triangle 0 2 4)⟩,
⟨9,.initial (.triangle 0 2 5)⟩,
⟨10,.initial (.triangle 0 2 6)⟩,
⟨11,.initial (.triangle 0 2 7)⟩,
⟨12,.initial (.triangle 0 2 8)⟩,
⟨13,.initial (.triangle 0 3 4)⟩,
⟨14,.initial (.triangle 0 3 5)⟩,
⟨15,.initial (.triangle 0 3 6)⟩,
⟨16,.initial (.triangle 0 3 7)⟩
]
def entries1 : List (Entry 9) := [
⟨17,.initial (.triangle 0 3 8)⟩,
⟨18,.initial (.triangle 0 4 5)⟩,
⟨19,.initial (.triangle 0 4 6)⟩,
⟨20,.initial (.triangle 0 4 8)⟩,
⟨21,.initial (.triangle 0 5 6)⟩,
⟨22,.initial (.triangle 0 5 7)⟩,
⟨23,.initial (.triangle 0 5 8)⟩,
⟨24,.initial (.triangle 0 6 7)⟩,
⟨25,.initial (.triangle 0 6 8)⟩,
⟨26,.initial (.triangle 1 2 3)⟩,
⟨27,.initial (.triangle 1 2 4)⟩,
⟨28,.initial (.triangle 1 2 5)⟩,
⟨29,.initial (.triangle 1 2 6)⟩,
⟨30,.initial (.triangle 1 2 8)⟩,
⟨31,.initial (.triangle 1 3 4)⟩,
⟨32,.initial (.triangle 1 3 5)⟩
]
def entries2 : List (Entry 9) := [
⟨33,.initial (.triangle 1 3 6)⟩,
⟨34,.initial (.triangle 1 3 8)⟩,
⟨35,.initial (.triangle 1 4 5)⟩,
⟨36,.initial (.triangle 1 4 6)⟩,
⟨37,.initial (.triangle 1 4 7)⟩,
⟨38,.initial (.triangle 1 5 6)⟩,
⟨39,.initial (.triangle 1 5 8)⟩,
⟨40,.initial (.triangle 2 3 4)⟩,
⟨41,.initial (.triangle 2 3 5)⟩,
⟨42,.initial (.triangle 2 3 6)⟩,
⟨43,.initial (.triangle 2 3 8)⟩,
⟨44,.initial (.triangle 2 4 5)⟩,
⟨45,.initial (.triangle 2 4 6)⟩,
⟨46,.initial (.triangle 2 4 8)⟩,
⟨47,.initial (.triangle 2 5 6)⟩,
⟨48,.initial (.triangle 2 5 8)⟩
]
def entries3 : List (Entry 9) := [
⟨49,.initial (.triangle 3 4 5)⟩,
⟨50,.initial (.triangle 3 4 6)⟩,
⟨51,.initial (.triangle 3 4 8)⟩,
⟨52,.initial (.triangle 3 5 6)⟩,
⟨53,.initial (.triangle 3 5 8)⟩,
⟨54,.initial (.triangle 4 5 6)⟩,
⟨55,.initial (.triangle 4 5 8)⟩,
⟨56,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨57,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨58,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨59,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨60,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨61,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨62,.initial (.switch [0,1,8] [(0,1),(0,8),(1,8)])⟩,
⟨63,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨64,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩
]
def entries4 : List (Entry 9) := [
⟨65,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨66,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨67,.initial (.switch [0,2,8] [(0,2),(0,8),(2,8)])⟩,
⟨68,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨69,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨70,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨71,.initial (.switch [0,3,8] [(0,3),(0,8),(3,8)])⟩,
⟨72,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨73,.initial (.switch [0,4,6] [(0,4),(0,6),(4,6)])⟩,
⟨74,.initial (.switch [0,4,7] [(0,4),(0,7),(4,7)])⟩,
⟨75,.initial (.switch [0,4,8] [(0,4),(0,8),(4,8)])⟩,
⟨76,.initial (.switch [0,5,6] [(0,5),(0,6),(5,6)])⟩,
⟨77,.initial (.switch [0,5,8] [(0,5),(0,8),(5,8)])⟩,
⟨78,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨79,.initial (.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨80,.initial (.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)])⟩
]
def entries5 : List (Entry 9) := [
⟨81,.initial (.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)])⟩,
⟨82,.initial (.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨83,.initial (.switch [1,2,3,5,6] [(1,2),(1,3),(1,5),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)])⟩,
⟨84,.initial (.switch [1,2,3,6,8] [(1,2),(1,3),(1,6),(1,8),(2,3),(2,6),(2,8),(3,6),(3,8),(6,8)])⟩,
⟨85,.initial (.switch [1,2,4,6,8] [(1,2),(1,4),(1,6),(1,8),(2,4),(2,6),(2,8),(4,6),(4,8),(6,8)])⟩,
⟨86,.initial (.switch [1,2,5,6,8] [(1,2),(1,5),(1,6),(1,8),(2,5),(2,6),(2,8),(5,6),(5,8),(6,8)])⟩,
⟨87,.initial (.switch [1,3,4,6,8] [(1,3),(1,4),(1,6),(1,8),(3,4),(3,6),(3,8),(4,6),(4,8),(6,8)])⟩,
⟨88,.initial (.switch [1,3,5,6,8] [(1,3),(1,5),(1,6),(1,8),(3,5),(3,6),(3,8),(5,6),(5,8),(6,8)])⟩,
⟨89,.initial (.switch [1,4,5,6,8] [(1,4),(1,5),(1,6),(1,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨90,.initial (.switch [2,3,4,6,8] [(2,3),(2,4),(2,6),(2,8),(3,4),(3,6),(3,8),(4,6),(4,8),(6,8)])⟩,
⟨91,.initial (.switch [2,3,5,6,7] [(2,3),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨92,.initial (.switch [2,4,5,6,8] [(2,4),(2,5),(2,6),(2,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨93,.initial (.switch [3,4,5,6,8] [(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨94,.derived ⟨0,30⟩ [.unit 7 35 false,.unit 1 18 false,.unit 2 19 false,.unit 3 20 false,.unit 8 36 false,.unit 13 52 false,.conflict 78]⟩,
⟨95,.derived ⟨590295810358705651712,54⟩ [.unit 4 21 false,.unit 3 20 false,.unit 1 18 false,.unit 8 36 false,.unit 9 37 false,.conflict 80]⟩,
⟨96,.derived ⟨590295810358706176000,58⟩ [.unit 4 21 false,.unit 3 20 false,.unit 13 52 false,.unit 14 53 false,.conflict 81]⟩
]
def entries6 : List (Entry 9) := [
⟨97,.derived ⟨290,309485009821345068724781056⟩ [.unit 62 24 true,.unit 59 21 true,.conflict 39]⟩,
⟨98,.derived ⟨296,309485009821345068724781056⟩ [.unit 71 56 true,.unit 69 53 true,.conflict 53]⟩,
⟨99,.derived ⟨266,0⟩ [.unit 71 56 true,.unit 62 24 true,.unit 57 19 true,.conflict 34]⟩,
⟨100,.derived ⟨280,0⟩ [.unit 71 56 true,.unit 75 72 true,.unit 68 52 true,.conflict 51]⟩,
⟨101,.derived ⟨296,0⟩ [.unit 77 88 true,.conflict 98]⟩,
⟨102,.derived ⟨590295810358705651712,58⟩ [.unit 2 19 false,.conflict 96]⟩,
⟨103,.derived ⟨290,0⟩ [.unit 77 88 true,.conflict 97]⟩,
⟨104,.derived ⟨304,0⟩ [.unit 75 72 true,.unit 72 69 true,.unit 77 88 true,.conflict 55]⟩,
⟨105,.derived ⟨264,48⟩ [.unit 18 69 false,.unit 71 56 true,.unit 99 1 true,.unit 95 2 false,.unit 67 40 true,.unit 63 35 true,.conflict 43]⟩,
⟨106,.derived ⟨100,0⟩ [.unit 76 86 true,.unit 65 37 true,.unit 66 38 true,.conflict 47]⟩,
⟨107,.derived ⟨98,0⟩ [.unit 76 86 true,.unit 60 22 true,.unit 59 21 true,.conflict 38]⟩,
⟨108,.derived ⟨96,16⟩ [.unit 76 86 true,.unit 106 2 true,.unit 107 1 true,.unit 94 3 false,.unit 69 53 true,.unit 70 54 true,.conflict 52]⟩,
⟨109,.derived ⟨76,0⟩ [.unit 70 54 true,.unit 63 35 true,.unit 66 38 true,.conflict 42]⟩,
⟨110,.derived ⟨72,16⟩ [.unit 108 5 true,.unit 18 69 false,.unit 70 54 true,.unit 109 2 true,.unit 95 1 false,.unit 57 19 true,.unit 60 22 true,.conflict 33]⟩,
⟨111,.derived ⟨0,60⟩ [.unit 14 53 false,.unit 13 52 false,.unit 18 69 false,.unit 8 36 false,.unit 9 37 false,.unit 7 35 false,.conflict 82]⟩,
⟨112,.derived ⟨64,16⟩ [.unit 108 5 true,.unit 18 69 false,.unit 110 3 true,.unit 102 1 false,.unit 60 22 true,.unit 111 2 false,.unit 56 18 true,.unit 66 38 true,.conflict 29]⟩
]
def entries7 : List (Entry 9) := [
⟨113,.derived ⟨68,0⟩ [.unit 112 4 false,.unit 73 70 true,.unit 64 36 true,.unit 66 38 true,.conflict 45]⟩,
⟨114,.derived ⟨66,0⟩ [.unit 112 4 false,.unit 73 70 true,.unit 60 22 true,.unit 58 20 true,.conflict 36]⟩,
⟨115,.derived ⟨64,40⟩ [.unit 114 1 true,.unit 4 21 false,.unit 113 2 true,.unit 9 37 false,.unit 1 18 false,.unit 14 53 false,.unit 7 35 false,.unit 2 19 false,.conflict 79]⟩,
⟨116,.derived ⟨72,0⟩ [.unit 112 4 false,.unit 73 70 true,.unit 68 52 true,.unit 70 54 true,.conflict 50]⟩,
⟨117,.derived ⟨80,0⟩ [.unit 73 70 true,.unit 116 3 true,.unit 115 5 false,.unit 72 69 true,.unit 76 86 true,.conflict 54]⟩,
⟨118,.derived ⟨64,0⟩ [.unit 112 4 false,.conflict 117]⟩,
⟨119,.derived ⟨0,282⟩ [.unit 118 6 true,.unit 20 72 false,.unit 17 56 false,.unit 25 104 false,.unit 13 52 false,.unit 15 54 false,.unit 19 70 false,.unit 6 24 false,.unit 3 20 false,.unit 5 22 false,.unit 2 19 false,.conflict 87]⟩,
⟨120,.derived ⟨0,306⟩ [.unit 118 6 true,.unit 20 72 false,.unit 18 69 false,.unit 19 70 false,.unit 23 88 false,.unit 25 104 false,.unit 21 86 false,.unit 6 24 false,.unit 3 20 false,.unit 5 22 false,.unit 4 21 false,.conflict 89]⟩,
⟨121,.derived ⟨0,298⟩ [.unit 118 6 true,.unit 17 56 false,.unit 14 53 false,.unit 15 54 false,.unit 23 88 false,.unit 25 104 false,.unit 21 86 false,.unit 6 24 false,.unit 5 22 false,.unit 2 19 false,.unit 4 21 false,.conflict 88]⟩,
⟨122,.derived ⟨146,0⟩ [.unit 61 23 true,.unit 74 71 true,.unit 58 20 true,.conflict 37]⟩,
⟨123,.derived ⟨8,50⟩ [.unit 120 8 false,.conflict 105]⟩,
⟨124,.derived ⟨28,0⟩ [.unit 68 52 true,.unit 63 35 true,.unit 64 36 true,.conflict 40]⟩,
⟨125,.derived ⟨8,34⟩ [.unit 118 6 true,.unit 4 21 false,.unit 5 22 false,.unit 21 86 false,.unit 123 4 false,.unit 100 8 true,.unit 25 104 false,.unit 23 88 false,.unit 6 24 false,.unit 124 2 true,.unit 12 40 false,.unit 10 38 false,.unit 9 37 false,.unit 1 18 false,.conflict 86]⟩,
⟨126,.derived ⟨0,38⟩ [.unit 118 6 true,.unit 125 3 true,.unit 2 19 false,.unit 14 53 false,.unit 15 54 false,.unit 4 21 false,.unit 5 22 false,.unit 21 86 false,.unit 10 38 false,.unit 7 35 false,.unit 9 37 false,.unit 1 18 false,.conflict 83]⟩,
⟨127,.derived ⟨276,0⟩ [.unit 67 40 true,.unit 75 72 true,.unit 64 36 true,.conflict 46]⟩,
⟨128,.derived ⟨0,42⟩ [.unit 121 8 false,.unit 126 2 false,.unit 127 4 true,.unit 18 69 false,.conflict 102]⟩
]
def entries8 : List (Entry 9) := [
⟨129,.derived ⟨0,34⟩ [.unit 125 3 true,.conflict 128]⟩,
⟨130,.derived ⟨262,0⟩ [.unit 56 18 true,.unit 62 24 true,.unit 67 40 true,.conflict 30]⟩,
⟨131,.derived ⟨0,312⟩ [.unit 118 6 true,.unit 17 56 false,.unit 23 88 false,.unit 25 104 false,.unit 14 53 false,.unit 15 54 false,.unit 21 86 false,.unit 19 70 false,.unit 13 52 false,.unit 18 69 false,.unit 20 72 false,.conflict 93]⟩,
⟨132,.derived ⟨4,40⟩ [.unit 129 1 false,.unit 56 18 true,.unit 130 8 true,.unit 131 4 false,.unit 58 20 true,.unit 64 36 true,.conflict 27]⟩,
⟨133,.derived ⟨0,40⟩ [.unit 118 6 true,.unit 129 1 false,.unit 21 86 false,.unit 15 54 false,.unit 14 53 false,.unit 132 2 true,.unit 10 38 false,.unit 7 35 false,.unit 111 4 false,.unit 9 37 false,.unit 122 7 true,.unit 24 103 false,.unit 16 55 false,.unit 22 87 false,.unit 11 39 false,.conflict 91]⟩,
⟨134,.derived ⟨16,32⟩ [.unit 129 1 false,.unit 133 3 false,.unit 57 19 true,.unit 68 52 true,.unit 58 20 true,.conflict 31]⟩,
⟨135,.derived ⟨0,36⟩ [.unit 118 6 true,.unit 129 1 false,.unit 133 3 false,.unit 99 8 true,.unit 134 4 true,.unit 20 72 false,.unit 18 69 false,.unit 19 70 false,.unit 23 88 false,.unit 25 104 false,.unit 21 86 false,.unit 10 38 false,.unit 9 37 false,.unit 12 40 false,.unit 8 36 false,.conflict 92]⟩,
⟨136,.derived ⟨0,32⟩ [.unit 129 1 false,.unit 133 3 false,.unit 57 19 true,.unit 135 2 false,.unit 63 35 true,.unit 56 18 true,.conflict 26]⟩,
⟨137,.derived ⟨6,0⟩ [.unit 136 5 false,.unit 65 37 true,.unit 59 21 true,.unit 56 18 true,.conflict 28]⟩,
⟨138,.derived ⟨12,0⟩ [.unit 136 5 false,.unit 65 37 true,.unit 69 53 true,.unit 63 35 true,.conflict 41]⟩,
⟨139,.derived ⟨4,16⟩ [.unit 136 5 false,.unit 65 37 true,.unit 137 1 true,.unit 138 3 true,.unit 119 8 false,.unit 77 88 true,.unit 67 40 true,.conflict 48]⟩,
⟨140,.derived ⟨0,18⟩ [.unit 136 5 false,.unit 118 6 true,.unit 139 2 true,.unit 8 36 false,.unit 10 38 false,.unit 19 70 false,.unit 5 22 false,.unit 3 20 false,.unit 94 3 false,.unit 1 18 false,.unit 101 8 true,.unit 25 104 false,.unit 20 72 false,.unit 6 24 false,.unit 12 40 false,.conflict 85]⟩,
⟨141,.derived ⟨10,0⟩ [.unit 136 5 false,.unit 59 21 true,.unit 69 53 true,.unit 57 19 true,.conflict 32]⟩,
⟨142,.derived ⟨0,16⟩ [.unit 136 5 false,.unit 118 6 true,.unit 19 70 false,.unit 139 2 true,.unit 10 38 false,.unit 8 36 false,.unit 140 1 false,.unit 103 8 true,.unit 25 104 false,.unit 20 72 false,.unit 12 40 false,.unit 141 3 true,.unit 15 54 false,.unit 13 52 false,.unit 7 35 false,.unit 17 56 false,.conflict 90]⟩,
⟨143,.derived ⟨256,0⟩ [.unit 142 4 false,.unit 136 5 false,.conflict 104]⟩,
⟨144,.derived ⟨590295810358705651712,0⟩ [.unit 142 4 false,.unit 136 5 false,.conflict 72]⟩
]
def entries9 : List (Entry 9) := [
⟨145,.derived ⟨0,20282409603651670423947251286016⟩ [.unit 143 8 true,.unit 118 6 true,.conflict 25]⟩,
⟨146,.derived ⟨2,0⟩ [.unit 136 5 false,.unit 142 4 false,.unit 144 69 true,.unit 59 21 true,.unit 58 20 true,.conflict 35]⟩,
⟨147,.derived ⟨0,4194304⟩ [.unit 146 1 true,.unit 118 6 true,.conflict 5]⟩,
⟨148,.derived ⟨0,16777216⟩ [.unit 146 1 true,.unit 143 8 true,.conflict 6]⟩,
⟨149,.derived ⟨0,12⟩ [.unit 118 6 true,.unit 143 8 true,.unit 146 1 true,.unit 145 104 false,.unit 148 24 false,.unit 147 22 false,.unit 17 56 false,.unit 2 19 false,.unit 15 54 false,.unit 10 38 false,.unit 12 40 false,.unit 1 18 false,.unit 7 35 false,.conflict 84]⟩,
⟨150,.derived ⟨4,0⟩ [.unit 136 5 false,.unit 142 4 false,.unit 144 69 true,.unit 65 37 true,.unit 64 36 true,.conflict 44]⟩,
⟨151,.derived ⟨0,8⟩ [.unit 150 2 true,.conflict 149]⟩,
⟨152,.derived ⟨9007199254740992,0⟩ [.unit 151 3 false,.unit 136 5 false,.conflict 69]⟩,
⟨153,.derived ⟨4503599627370496,0⟩ [.unit 151 3 false,.unit 142 4 false,.conflict 68]⟩,
⟨154,.derived ⟨0,0⟩ [.unit 153 52 true,.unit 152 53 true,.unit 144 69 true,.conflict 49]⟩
]
def tree : Tree 9 := (.split 81 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.split 65 (.bucket entries3) (.bucket entries4)))) (.split 113 (.split 97 (.bucket entries5) (.bucket entries6)) (.split 129 (.bucket entries7) (.split 145 (.bucket entries8) (.bucket entries9)))))
theorem checked0 : entries0.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked5 : entries5.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked6 : entries6.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked7 : entries7.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked8 : entries8.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked9 : entries9.all (tree.checkEntry gain 8) = true := by decide +kernel
end UniformD91AllH58Seed05
end Erdos23SwitchSat
