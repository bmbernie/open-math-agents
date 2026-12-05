import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH57Seed07
def weights : List ℕ := [5,3,2,2,2,2,2,1,1,1,1]
def gain (i : Fin 11) : ℕ := weights.get i
def entries0 : List (Entry 11) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 6)⟩,
⟨6,.initial (.triangle 0 1 7)⟩,
⟨7,.initial (.triangle 0 1 8)⟩,
⟨8,.initial (.triangle 0 1 9)⟩,
⟨9,.initial (.triangle 0 1 10)⟩,
⟨10,.initial (.triangle 0 2 3)⟩,
⟨11,.initial (.triangle 0 2 4)⟩,
⟨12,.initial (.triangle 0 2 5)⟩,
⟨13,.initial (.triangle 0 2 6)⟩,
⟨14,.initial (.triangle 0 2 7)⟩,
⟨15,.initial (.triangle 0 2 8)⟩,
⟨16,.initial (.triangle 0 3 4)⟩
]
def entries1 : List (Entry 11) := [
⟨17,.initial (.triangle 0 3 5)⟩,
⟨18,.initial (.triangle 0 3 6)⟩,
⟨19,.initial (.triangle 0 3 7)⟩,
⟨20,.initial (.triangle 0 3 8)⟩,
⟨21,.initial (.triangle 0 4 5)⟩,
⟨22,.initial (.triangle 0 4 6)⟩,
⟨23,.initial (.triangle 0 4 7)⟩,
⟨24,.initial (.triangle 0 4 8)⟩,
⟨25,.initial (.triangle 0 5 6)⟩,
⟨26,.initial (.triangle 0 5 7)⟩,
⟨27,.initial (.triangle 0 5 8)⟩,
⟨28,.initial (.triangle 0 5 9)⟩,
⟨29,.initial (.triangle 0 5 10)⟩,
⟨30,.initial (.triangle 0 6 7)⟩,
⟨31,.initial (.triangle 0 6 8)⟩,
⟨32,.initial (.triangle 0 6 9)⟩
]
def entries2 : List (Entry 11) := [
⟨33,.initial (.triangle 0 6 10)⟩,
⟨34,.initial (.triangle 0 7 8)⟩,
⟨35,.initial (.triangle 0 8 9)⟩,
⟨36,.initial (.triangle 0 8 10)⟩,
⟨37,.initial (.triangle 1 2 3)⟩,
⟨38,.initial (.triangle 1 2 4)⟩,
⟨39,.initial (.triangle 1 2 5)⟩,
⟨40,.initial (.triangle 1 2 6)⟩,
⟨41,.initial (.triangle 1 2 7)⟩,
⟨42,.initial (.triangle 1 2 8)⟩,
⟨43,.initial (.triangle 1 3 4)⟩,
⟨44,.initial (.triangle 1 3 5)⟩,
⟨45,.initial (.triangle 1 3 6)⟩,
⟨46,.initial (.triangle 1 3 7)⟩,
⟨47,.initial (.triangle 1 3 8)⟩,
⟨48,.initial (.triangle 1 3 9)⟩
]
def entries3 : List (Entry 11) := [
⟨49,.initial (.triangle 1 3 10)⟩,
⟨50,.initial (.triangle 1 4 5)⟩,
⟨51,.initial (.triangle 1 4 6)⟩,
⟨52,.initial (.triangle 1 4 7)⟩,
⟨53,.initial (.triangle 1 4 8)⟩,
⟨54,.initial (.triangle 1 4 9)⟩,
⟨55,.initial (.triangle 1 4 10)⟩,
⟨56,.initial (.triangle 1 5 6)⟩,
⟨57,.initial (.triangle 1 5 7)⟩,
⟨58,.initial (.triangle 1 5 8)⟩,
⟨59,.initial (.triangle 1 6 7)⟩,
⟨60,.initial (.triangle 1 6 8)⟩,
⟨61,.initial (.triangle 1 7 8)⟩,
⟨62,.initial (.triangle 1 7 9)⟩,
⟨63,.initial (.triangle 1 7 10)⟩,
⟨64,.initial (.triangle 1 9 10)⟩
]
def entries4 : List (Entry 11) := [
⟨65,.initial (.triangle 2 3 4)⟩,
⟨66,.initial (.triangle 2 3 5)⟩,
⟨67,.initial (.triangle 2 3 6)⟩,
⟨68,.initial (.triangle 2 4 5)⟩,
⟨69,.initial (.triangle 2 4 6)⟩,
⟨70,.initial (.triangle 2 5 6)⟩,
⟨71,.initial (.triangle 3 4 5)⟩,
⟨72,.initial (.triangle 3 4 6)⟩,
⟨73,.initial (.triangle 3 4 7)⟩,
⟨74,.initial (.triangle 3 4 9)⟩,
⟨75,.initial (.triangle 3 4 10)⟩,
⟨76,.initial (.triangle 3 5 6)⟩,
⟨77,.initial (.triangle 3 7 9)⟩,
⟨78,.initial (.triangle 3 7 10)⟩,
⟨79,.initial (.triangle 3 9 10)⟩,
⟨80,.initial (.triangle 4 5 6)⟩
]
def entries5 : List (Entry 11) := [
⟨81,.initial (.triangle 4 7 9)⟩,
⟨82,.initial (.triangle 4 7 10)⟩,
⟨83,.initial (.triangle 4 9 10)⟩,
⟨84,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨85,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨86,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨87,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨88,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨89,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨90,.initial (.switch [0,1,8] [(0,1),(0,8),(1,8)])⟩,
⟨91,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨92,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨93,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨94,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨95,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨96,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩
]
def entries6 : List (Entry 11) := [
⟨97,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨98,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨99,.initial (.switch [0,4,6] [(0,4),(0,6),(4,6)])⟩,
⟨100,.initial (.switch [0,5,6] [(0,5),(0,6),(5,6)])⟩,
⟨101,.initial (.switch [0,1,3,7] [(0,3),(0,7),(1,3),(1,7),(3,7)])⟩,
⟨102,.initial (.switch [0,1,3,9] [(0,3),(0,9),(1,3),(1,9),(3,9)])⟩,
⟨103,.initial (.switch [0,1,3,10] [(0,3),(0,10),(1,3),(1,10),(3,10)])⟩,
⟨104,.initial (.switch [0,1,4,7] [(0,4),(0,7),(1,4),(1,7),(4,7)])⟩,
⟨105,.initial (.switch [0,1,4,9] [(0,4),(0,9),(1,4),(1,9),(4,9)])⟩,
⟨106,.initial (.switch [0,1,4,10] [(0,4),(0,10),(1,4),(1,10),(4,10)])⟩,
⟨107,.initial (.switch [0,2,7,8] [(0,2),(0,7),(0,8),(2,7),(2,8),(7,8)])⟩,
⟨108,.initial (.switch [0,3,7,8] [(0,3),(0,7),(0,8),(3,7),(3,8),(7,8)])⟩,
⟨109,.initial (.switch [0,3,7,9] [(0,3),(0,7),(0,9),(3,7),(3,9),(7,9)])⟩,
⟨110,.initial (.switch [0,3,7,10] [(0,3),(0,7),(0,10),(3,7),(3,10),(7,10)])⟩,
⟨111,.initial (.switch [0,3,9,10] [(0,3),(0,9),(0,10),(3,9),(3,10),(9,10)])⟩,
⟨112,.initial (.switch [0,4,7,8] [(0,4),(0,7),(0,8),(4,7),(4,8),(7,8)])⟩
]
def entries7 : List (Entry 11) := [
⟨113,.initial (.switch [0,4,7,9] [(0,4),(0,7),(0,9),(4,7),(4,9),(7,9)])⟩,
⟨114,.initial (.switch [0,4,7,10] [(0,4),(0,7),(0,10),(4,7),(4,10),(7,10)])⟩,
⟨115,.initial (.switch [0,4,9,10] [(0,4),(0,9),(0,10),(4,9),(4,10),(9,10)])⟩,
⟨116,.initial (.switch [0,5,7,8] [(0,5),(0,7),(0,8),(5,7),(5,8),(7,8)])⟩,
⟨117,.initial (.switch [0,6,7,8] [(0,6),(0,7),(0,8),(6,7),(6,8),(7,8)])⟩,
⟨118,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨119,.initial (.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨120,.initial (.switch [1,2,3,6] [(1,2),(1,3),(1,6),(2,3),(2,6),(3,6)])⟩,
⟨121,.initial (.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨122,.initial (.switch [1,2,4,6] [(1,2),(1,4),(1,6),(2,4),(2,6),(4,6)])⟩,
⟨123,.initial (.switch [1,2,5,6] [(1,2),(1,5),(1,6),(2,5),(2,6),(5,6)])⟩,
⟨124,.initial (.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)])⟩,
⟨125,.initial (.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)])⟩,
⟨126,.initial (.switch [1,3,5,6] [(1,3),(1,5),(1,6),(3,5),(3,6),(5,6)])⟩,
⟨127,.initial (.switch [1,4,5,6] [(1,4),(1,5),(1,6),(4,5),(4,6),(5,6)])⟩,
⟨128,.initial (.switch [1,5,6,7,8] [(1,5),(1,6),(1,7),(1,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)])⟩
]
def entries8 : List (Entry 11) := [
⟨129,.initial (.switch [1,5,6,8,9] [(1,5),(1,6),(1,8),(1,9),(5,6),(5,8),(5,9),(6,8),(6,9),(8,9)])⟩,
⟨130,.initial (.switch [1,5,6,8,10] [(1,5),(1,6),(1,8),(1,10),(5,6),(5,8),(5,10),(6,8),(6,10),(8,10)])⟩,
⟨131,.initial (.switch [2,3,4,5,6] [(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨132,.initial (.switch [2,3,4,5,7] [(2,3),(2,4),(2,5),(2,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨133,.initial (.switch [2,3,4,5,8] [(2,3),(2,4),(2,5),(2,8),(3,4),(3,5),(3,8),(4,5),(4,8),(5,8)])⟩,
⟨134,.initial (.switch [2,3,4,6,7] [(2,3),(2,4),(2,6),(2,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨135,.initial (.switch [2,3,4,6,8] [(2,3),(2,4),(2,6),(2,8),(3,4),(3,6),(3,8),(4,6),(4,8),(6,8)])⟩,
⟨136,.initial (.switch [2,3,5,6,7] [(2,3),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨137,.initial (.switch [2,3,5,6,8] [(2,3),(2,5),(2,6),(2,8),(3,5),(3,6),(3,8),(5,6),(5,8),(6,8)])⟩,
⟨138,.initial (.switch [2,4,5,6,7] [(2,4),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨139,.initial (.switch [2,4,5,6,8] [(2,4),(2,5),(2,6),(2,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨140,.initial (.switch [3,4,5,6,7] [(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨141,.initial (.switch [3,4,5,6,8] [(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨142,.derived ⟨77371252473350665694871552,42⟩ [.unit 4 21 false,.unit 2 19 false,.unit 17 53 false,.conflict 126]⟩,
⟨143,.derived ⟨2658455991569834106990855555383296144,34603010⟩ [.unit 54 73 false,.unit 8 9 false,.conflict 113]⟩,
⟨144,.derived ⟨16,42991618⟩ [.unit 62 121 false,.unit 6 7 false,.unit 52 71 false,.conflict 143]⟩
]
def entries9 : List (Entry 11) := [
⟨145,.derived ⟨77371252455336267181195264,106⟩ [.unit 5 22 false,.unit 18 54 false,.conflict 142]⟩,
⟨146,.derived ⟨136,42467330⟩ [.unit 46 55 false,.unit 62 121 false,.unit 8 9 false,.unit 48 57 false,.conflict 109]⟩,
⟨147,.derived ⟨34604568,18889465931478580854784⟩ [.unit 95 52 true,.unit 75 58 false,.unit 105 73 true,.unit 83 154 false,.unit 74 57 false,.conflict 111]⟩,
⟨148,.derived ⟨60847306182207466608108991676416,800⟩ [.unit 28 89 false,.unit 27 88 false,.unit 35 137 false,.conflict 129]⟩,
⟨149,.derived ⟨392,25690112⟩ [.unit 46 55 false,.unit 61 120 false,.unit 47 56 false,.conflict 108]⟩,
⟨150,.derived ⟨77371252455336267214749696,866⟩ [.unit 4 21 false,.unit 7 24 false,.unit 5 22 false,.unit 32 105 false,.unit 31 104 false,.conflict 148]⟩,
⟨151,.derived ⟨88,0⟩ [.unit 95 52 true,.unit 99 70 true,.unit 97 54 true,.conflict 72]⟩,
⟨152,.derived ⟨33554432,866⟩ [.unit 25 86 false,.conflict 150]⟩,
⟨153,.derived ⟨56,0⟩ [.unit 95 52 true,.unit 98 69 true,.unit 96 53 true,.conflict 71]⟩,
⟨154,.derived ⟨33556120,8912896⟩ [.unit 95 52 true,.unit 43 20 false,.unit 105 73 true,.unit 46 55 false,.unit 74 57 false,.unit 109 121 true,.unit 81 71 false,.unit 147 74 false,.unit 106 26 true,.unit 114 122 true,.conflict 63]⟩,
⟨155,.derived ⟨0,1378⟩ [.unit 4 21 false,.unit 7 24 false,.unit 5 22 false,.unit 27 88 false,.unit 25 86 false,.unit 31 104 false,.unit 9 26 false,.unit 29 90 false,.unit 33 106 false,.unit 36 138 false,.conflict 130]⟩,
⟨156,.derived ⟨1552,436849163854938112⟩ [.unit 74 73 false,.unit 79 154 false,.unit 75 74 false,.conflict 115]⟩,
⟨157,.derived ⟨33556120,8388608⟩ [.unit 95 52 true,.unit 154 19 false,.unit 102 57 true,.unit 74 73 false,.unit 105 20 true,.unit 52 71 false,.unit 113 121 true,.unit 77 55 false,.unit 156 58 false,.unit 103 26 true,.unit 110 122 true,.conflict 63]⟩,
⟨158,.derived ⟨34080408,0⟩ [.unit 95 52 true,.unit 102 57 true,.unit 74 73 false,.unit 157 23 false,.unit 101 55 true,.unit 73 71 false,.unit 77 121 false,.conflict 113]⟩,
⟨159,.derived ⟨0,482⟩ [.unit 4 21 false,.unit 7 24 false,.unit 5 22 false,.unit 27 88 false,.unit 25 86 false,.unit 31 104 false,.unit 6 23 false,.unit 26 87 false,.unit 30 103 false,.unit 34 120 false,.conflict 128]⟩,
⟨160,.derived ⟨33554456,322⟩ [.unit 153 5 true,.unit 159 7 false,.unit 155 10 false,.unit 95 52 true,.unit 152 9 false,.unit 157 23 false,.unit 158 19 true,.unit 43 20 false,.unit 104 71 true,.unit 105 73 true,.unit 81 121 false,.unit 73 55 false,.unit 74 57 false,.conflict 109]⟩
]
def entries10 : List (Entry 11) := [
⟨161,.derived ⟨1544,101187584⟩ [.unit 48 57 false,.unit 49 58 false,.unit 64 154 false,.conflict 111]⟩,
⟨162,.derived ⟨1176,34078722⟩ [.unit 8 9 false,.unit 95 52 true,.unit 43 20 false,.unit 146 23 false,.unit 104 71 true,.unit 73 55 false,.unit 161 26 false,.unit 106 74 true,.unit 75 58 false,.unit 82 122 false,.conflict 110]⟩,
⟨163,.derived ⟨67110040,33554434⟩ [.unit 162 19 false,.unit 95 52 true,.unit 103 58 true,.unit 75 74 false,.unit 106 20 true,.unit 144 23 false,.unit 101 55 true,.unit 73 71 false,.unit 78 122 false,.conflict 114]⟩,
⟨164,.derived ⟨9961624,0⟩ [.unit 95 52 true,.unit 101 55 true,.unit 104 71 true,.conflict 73]⟩,
⟨165,.derived ⟨525976,288230376252375040⟩ [.unit 64 154 false,.unit 95 52 true,.unit 75 74 false,.unit 156 57 false,.unit 115 73 true,.unit 54 20 false,.unit 164 23 true,.unit 63 122 false,.unit 62 121 false,.unit 114 71 true,.unit 109 55 true,.conflict 73]⟩,
⟨166,.derived ⟨24,322⟩ [.unit 153 5 true,.unit 95 52 true,.unit 155 10 false,.unit 159 7 false,.unit 160 25 true,.unit 8 9 false,.unit 162 19 false,.unit 163 26 true,.unit 64 154 false,.unit 165 58 false,.unit 111 57 true,.unit 74 73 false,.unit 115 74 true,.unit 55 20 false,.unit 164 23 true,.unit 63 122 false,.unit 62 121 false,.unit 110 55 true,.unit 113 71 true,.conflict 73]⟩,
⟨167,.derived ⟨24,320⟩ [.unit 95 52 true,.unit 166 1 false,.unit 85 19 true,.unit 86 20 true,.conflict 43]⟩,
⟨168,.derived ⟨14,0⟩ [.unit 85 19 true,.unit 91 35 true,.unit 84 18 true,.conflict 37]⟩,
⟨169,.derived ⟨0,244⟩ [.unit 12 37 false,.unit 25 86 false,.unit 21 69 false,.unit 11 36 false,.unit 13 38 false,.unit 22 70 false,.unit 23 71 false,.unit 26 87 false,.unit 30 103 false,.unit 14 39 false,.conflict 138]⟩,
⟨170,.derived ⟨0,372⟩ [.unit 15 40 false,.unit 11 36 false,.unit 13 38 false,.unit 24 72 false,.unit 22 70 false,.unit 31 104 false,.unit 21 69 false,.unit 25 86 false,.unit 27 88 false,.unit 12 37 false,.conflict 139]⟩,
⟨171,.derived ⟨10,320⟩ [.unit 167 4 true,.unit 85 19 true,.unit 168 2 true,.unit 170 5 false,.unit 87 21 true,.unit 96 53 true,.conflict 44]⟩,
⟨172,.derived ⟨0,86⟩ [.unit 3 20 false,.unit 5 22 false,.unit 22 70 false,.unit 1 18 false,.unit 13 38 false,.unit 11 36 false,.conflict 122]⟩,
⟨173,.derived ⟨44,0⟩ [.unit 91 35 true,.unit 96 53 true,.unit 93 37 true,.conflict 66]⟩,
⟨174,.derived ⟨8,320⟩ [.unit 167 4 true,.unit 22 70 false,.unit 171 1 true,.unit 5 22 false,.unit 3 20 false,.unit 172 2 false,.unit 173 5 true,.unit 21 69 false,.unit 25 86 false,.unit 4 21 false,.conflict 127]⟩,
⟨175,.derived ⟨0,114⟩ [.unit 4 21 false,.unit 25 86 false,.unit 5 22 false,.unit 22 70 false,.unit 3 20 false,.unit 21 69 false,.conflict 127]⟩,
⟨176,.derived ⟨12,66⟩ [.unit 91 35 true,.unit 173 5 true,.unit 175 4 false,.unit 95 52 true,.unit 92 36 true,.conflict 65]⟩
]
def entries11 : List (Entry 11) := [
⟨177,.derived ⟨8,66⟩ [.unit 5 22 false,.unit 176 2 true,.unit 1 18 false,.unit 13 38 false,.unit 172 4 false,.unit 153 5 true,.unit 25 86 false,.unit 4 21 false,.unit 12 37 false,.conflict 123]⟩,
⟨178,.derived ⟨26,0⟩ [.unit 85 19 true,.unit 95 52 true,.unit 86 20 true,.conflict 43]⟩,
⟨179,.derived ⟨136,64⟩ [.unit 174 8 false,.unit 177 1 false,.unit 90 24 true,.unit 85 19 true,.unit 89 23 true,.conflict 149]⟩,
⟨180,.derived ⟨8,64⟩ [.unit 177 1 false,.unit 85 19 true,.unit 168 2 true,.unit 178 4 true,.unit 179 7 true,.unit 169 5 false,.unit 87 21 true,.unit 96 53 true,.conflict 44]⟩,
⟨181,.derived ⟨10,0⟩ [.unit 180 6 false,.unit 97 54 true,.unit 85 19 true,.unit 88 22 true,.conflict 45]⟩,
⟨182,.derived ⟨40,0⟩ [.unit 180 6 false,.unit 97 54 true,.unit 100 86 true,.unit 96 53 true,.conflict 76]⟩,
⟨183,.derived ⟨8,4⟩ [.unit 180 6 false,.unit 151 4 true,.unit 182 5 true,.unit 21 69 false,.unit 181 1 true,.unit 4 21 false,.unit 3 20 false,.unit 1 18 false,.unit 11 36 false,.unit 12 37 false,.conflict 121]⟩,
⟨184,.derived ⟨72,0⟩ [.unit 97 54 true,.unit 183 2 false,.unit 94 38 true,.unit 91 35 true,.conflict 67]⟩,
⟨185,.derived ⟨8,0⟩ [.unit 180 6 false,.conflict 184]⟩,
⟨186,.derived ⟨0,50⟩ [.unit 185 3 true,.unit 4 21 false,.unit 2 19 false,.unit 17 53 false,.unit 16 52 false,.unit 21 69 false,.unit 3 20 false,.conflict 124]⟩,
⟨187,.derived ⟨84,0⟩ [.unit 94 38 true,.unit 92 36 true,.unit 99 70 true,.conflict 69]⟩,
⟨188,.derived ⟨70,0⟩ [.unit 94 38 true,.unit 88 22 true,.unit 84 18 true,.conflict 40]⟩,
⟨189,.derived ⟨68,0⟩ [.unit 94 38 true,.unit 187 4 true,.unit 188 1 true,.unit 186 5 false,.unit 100 86 true,.unit 93 37 true,.conflict 70]⟩,
⟨190,.derived ⟨0,82⟩ [.unit 185 3 true,.unit 2 19 false,.unit 5 22 false,.unit 18 54 false,.unit 22 70 false,.unit 16 52 false,.unit 3 20 false,.conflict 125]⟩,
⟨191,.derived ⟨52,0⟩ [.unit 93 37 true,.unit 92 36 true,.unit 98 69 true,.conflict 68]⟩,
⟨192,.derived ⟨36,0⟩ [.unit 189 6 true,.unit 93 37 true,.unit 191 4 true,.unit 190 1 false,.unit 84 18 true,.unit 87 21 true,.conflict 39]⟩
]
def entries12 : List (Entry 11) := [
⟨193,.derived ⟨4,144⟩ [.unit 185 3 true,.unit 192 5 true,.unit 21 69 false,.unit 16 52 false,.unit 189 6 true,.unit 22 70 false,.unit 17 53 false,.unit 25 86 false,.unit 18 54 false,.unit 23 71 false,.unit 30 103 false,.unit 26 87 false,.unit 19 55 false,.conflict 140]⟩,
⟨194,.derived ⟨4,272⟩ [.unit 185 3 true,.unit 192 5 true,.unit 21 69 false,.unit 16 52 false,.unit 189 6 true,.unit 22 70 false,.unit 17 53 false,.unit 25 86 false,.unit 18 54 false,.unit 31 104 false,.unit 20 56 false,.unit 24 72 false,.unit 27 88 false,.conflict 141]⟩,
⟨195,.derived ⟨4,16⟩ [.unit 185 3 true,.unit 192 5 true,.unit 189 6 true,.unit 25 86 false,.unit 145 1 false,.unit 84 18 true,.unit 193 7 false,.unit 89 23 true,.unit 41 39 false,.unit 194 8 false,.unit 90 24 true,.unit 42 40 false,.unit 61 120 false,.conflict 107]⟩,
⟨196,.derived ⟨6,0⟩ [.unit 84 18 true,.unit 195 4 false,.unit 92 36 true,.unit 86 20 true,.conflict 38]⟩,
⟨197,.derived ⟨4,0⟩ [.unit 185 3 true,.unit 189 6 true,.unit 192 5 true,.unit 25 86 false,.unit 145 1 false,.conflict 196]⟩,
⟨198,.derived ⟨0,34359738368⟩ [.unit 197 2 true,.unit 185 3 true,.conflict 10]⟩,
⟨199,.derived ⟨0,352⟩ [.unit 185 3 true,.unit 197 2 true,.unit 198 35 false,.unit 27 88 false,.unit 17 53 false,.unit 12 37 false,.unit 15 40 false,.unit 20 56 false,.unit 18 54 false,.unit 13 38 false,.unit 31 104 false,.unit 25 86 false,.conflict 137]⟩,
⟨200,.derived ⟨82,0⟩ [.unit 86 20 true,.unit 99 70 true,.unit 88 22 true,.conflict 51]⟩,
⟨201,.derived ⟨50,0⟩ [.unit 86 20 true,.unit 98 69 true,.unit 87 21 true,.conflict 50]⟩,
⟨202,.derived ⟨0,224⟩ [.unit 197 2 true,.unit 185 3 true,.unit 198 35 false,.unit 25 86 false,.unit 17 53 false,.unit 12 37 false,.unit 13 38 false,.unit 18 54 false,.unit 30 103 false,.unit 14 39 false,.unit 26 87 false,.unit 19 55 false,.conflict 136]⟩,
⟨203,.derived ⟨18,0⟩ [.unit 86 20 true,.unit 200 6 true,.unit 201 5 true,.unit 199 8 false,.unit 90 24 true,.unit 53 72 false,.unit 202 7 false,.unit 89 23 true,.unit 52 71 false,.unit 61 120 false,.conflict 112]⟩,
⟨204,.derived ⟨0,66⟩ [.unit 185 3 true,.unit 197 2 true,.unit 198 35 false,.unit 1 18 false,.unit 2 19 false,.unit 18 54 false,.unit 13 38 false,.unit 5 22 false,.conflict 120]⟩,
⟨205,.derived ⟨0,34⟩ [.unit 197 2 true,.unit 185 3 true,.unit 198 35 false,.unit 1 18 false,.unit 2 19 false,.unit 12 37 false,.unit 17 53 false,.unit 4 21 false,.conflict 119]⟩,
⟨206,.derived ⟨16,0⟩ [.unit 203 1 true,.unit 204 6 false,.unit 99 70 true,.unit 205 5 false,.unit 100 86 true,.unit 98 69 true,.conflict 80]⟩,
⟨207,.derived ⟨0,4503599627370496⟩ [.unit 206 4 true,.unit 185 3 true,.conflict 16]⟩,
⟨208,.derived ⟨0,68719476736⟩ [.unit 206 4 true,.unit 197 2 true,.conflict 11]⟩
]
def entries13 : List (Entry 11) := [
⟨209,.derived ⟨0,2⟩ [.unit 185 3 true,.unit 206 4 true,.unit 197 2 true,.unit 207 52 false,.unit 198 35 false,.unit 208 36 false,.unit 2 19 false,.unit 3 20 false,.unit 1 18 false,.conflict 118]⟩,
⟨210,.derived ⟨96,0⟩ [.unit 209 1 false,.unit 87 21 true,.unit 88 22 true,.unit 100 86 true,.conflict 56]⟩,
⟨211,.derived ⟨0,192⟩ [.unit 206 4 true,.unit 197 2 true,.unit 185 3 true,.unit 207 52 false,.unit 208 36 false,.unit 198 35 false,.unit 22 70 false,.unit 13 38 false,.unit 18 54 false,.unit 23 71 false,.unit 30 103 false,.unit 14 39 false,.unit 19 55 false,.conflict 134]⟩,
⟨212,.derived ⟨0,288⟩ [.unit 185 3 true,.unit 206 4 true,.unit 197 2 true,.unit 207 52 false,.unit 208 36 false,.unit 198 35 false,.unit 21 69 false,.unit 17 53 false,.unit 12 37 false,.unit 20 56 false,.unit 24 72 false,.unit 15 40 false,.unit 27 88 false,.conflict 133]⟩,
⟨213,.derived ⟨0,96⟩ [.unit 185 3 true,.unit 197 2 true,.unit 206 4 true,.unit 207 52 false,.unit 208 36 false,.unit 198 35 false,.unit 21 69 false,.unit 17 53 false,.unit 12 37 false,.unit 18 54 false,.unit 13 38 false,.unit 22 70 false,.unit 25 86 false,.conflict 131]⟩,
⟨214,.derived ⟨0,128⟩ [.unit 197 2 true,.unit 185 3 true,.unit 206 4 true,.unit 207 52 false,.unit 208 36 false,.unit 198 35 false,.unit 23 71 false,.unit 14 39 false,.unit 19 55 false,.unit 211 6 false,.unit 210 5 true,.unit 12 37 false,.unit 17 53 false,.unit 21 69 false,.unit 26 87 false,.conflict 132]⟩,
⟨215,.derived ⟨8388608,0⟩ [.unit 214 7 false,.unit 209 1 false,.conflict 89]⟩,
⟨216,.derived ⟨0,320⟩ [.unit 185 3 true,.unit 206 4 true,.unit 197 2 true,.unit 207 52 false,.unit 208 36 false,.unit 198 35 false,.unit 22 70 false,.unit 13 38 false,.unit 18 54 false,.unit 20 56 false,.unit 24 72 false,.unit 15 40 false,.unit 31 104 false,.conflict 135]⟩,
⟨217,.derived ⟨32,0⟩ [.unit 209 1 false,.unit 215 23 true,.unit 214 7 false,.unit 87 21 true,.unit 210 6 true,.unit 57 87 false,.unit 216 8 false,.unit 90 24 true,.unit 58 88 false,.unit 61 120 false,.conflict 116]⟩,
⟨218,.derived ⟨0,256⟩ [.unit 217 5 true,.conflict 212]⟩,
⟨219,.derived ⟨0,64⟩ [.unit 217 5 true,.conflict 213]⟩,
⟨220,.derived ⟨16777216,0⟩ [.unit 218 8 false,.unit 209 1 false,.conflict 90]⟩,
⟨221,.derived ⟨4194304,0⟩ [.unit 219 6 false,.unit 209 1 false,.conflict 88]⟩,
⟨222,.derived ⟨0,20282409603651670423947251286016⟩ [.unit 220 24 true,.unit 221 22 true,.conflict 60]⟩,
⟨223,.derived ⟨0,1329227995784915872903807060280344576⟩ [.unit 220 24 true,.unit 215 23 true,.conflict 61]⟩,
⟨224,.derived ⟨0,10141204801825835211973625643008⟩ [.unit 221 22 true,.unit 215 23 true,.conflict 59]⟩
]
def entries14 : List (Entry 11) := [
⟨225,.derived ⟨0,0⟩ [.unit 223 120 false,.unit 222 104 false,.unit 214 7 false,.unit 218 8 false,.unit 219 6 false,.unit 224 103 false,.conflict 117]⟩
]
def tree : Tree 11 := (.split 113 (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 81 (.split 65 (.bucket entries3) (.bucket entries4)) (.split 97 (.bucket entries5) (.bucket entries6)))) (.split 177 (.split 145 (.split 129 (.bucket entries7) (.bucket entries8)) (.split 161 (.bucket entries9) (.bucket entries10))) (.split 209 (.split 193 (.bucket entries11) (.bucket entries12)) (.split 225 (.bucket entries13) (.bucket entries14)))))
theorem checked0 : entries0.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked4 : entries4.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked5 : entries5.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked6 : entries6.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked7 : entries7.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked8 : entries8.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked9 : entries9.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked10 : entries10.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked11 : entries11.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked12 : entries12.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked13 : entries13.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked14 : entries14.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD91AllH57Seed07
end Erdos23SwitchSat
