import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH57Seed17
def weights : List ℕ := [4,3,3,3,3,1,1,1]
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
⟨13,.initial (.triangle 0 3 5)⟩,
⟨14,.initial (.triangle 0 3 6)⟩,
⟨15,.initial (.triangle 0 3 7)⟩,
⟨16,.initial (.triangle 0 4 5)⟩
]
def entries1 : List (Entry 8) := [
⟨17,.initial (.triangle 0 4 6)⟩,
⟨18,.initial (.triangle 0 4 7)⟩,
⟨19,.initial (.triangle 0 5 6)⟩,
⟨20,.initial (.triangle 0 5 7)⟩,
⟨21,.initial (.triangle 0 6 7)⟩,
⟨22,.initial (.triangle 1 2 3)⟩,
⟨23,.initial (.triangle 1 2 4)⟩,
⟨24,.initial (.triangle 1 2 5)⟩,
⟨25,.initial (.triangle 1 2 6)⟩,
⟨26,.initial (.triangle 1 2 7)⟩,
⟨27,.initial (.triangle 1 3 4)⟩,
⟨28,.initial (.triangle 1 3 5)⟩,
⟨29,.initial (.triangle 1 3 6)⟩,
⟨30,.initial (.triangle 1 3 7)⟩,
⟨31,.initial (.triangle 1 4 5)⟩,
⟨32,.initial (.triangle 1 4 6)⟩
]
def entries2 : List (Entry 8) := [
⟨33,.initial (.triangle 1 4 7)⟩,
⟨34,.initial (.triangle 2 3 4)⟩,
⟨35,.initial (.triangle 2 3 5)⟩,
⟨36,.initial (.triangle 2 3 6)⟩,
⟨37,.initial (.triangle 2 3 7)⟩,
⟨38,.initial (.triangle 2 4 5)⟩,
⟨39,.initial (.triangle 2 4 6)⟩,
⟨40,.initial (.triangle 2 4 7)⟩,
⟨41,.initial (.triangle 2 6 7)⟩,
⟨42,.initial (.triangle 3 4 5)⟩,
⟨43,.initial (.triangle 3 4 6)⟩,
⟨44,.initial (.triangle 3 4 7)⟩,
⟨45,.initial (.triangle 3 6 7)⟩,
⟨46,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨47,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨48,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩
]
def entries3 : List (Entry 8) := [
⟨49,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨50,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨51,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨52,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨53,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨54,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨55,.initial (.switch [2,3,4] [(2,3),(2,4),(3,4)])⟩,
⟨56,.initial (.switch [0,1,2,3] [(0,1),(0,2),(1,3),(2,3)])⟩,
⟨57,.initial (.switch [0,1,2,3] [(0,2),(0,3),(1,2),(1,3)])⟩,
⟨58,.initial (.switch [0,1,2,3] [(0,2),(1,2),(1,3),(2,3)])⟩,
⟨59,.initial (.switch [0,1,2,4] [(0,1),(0,2),(1,4),(2,4)])⟩,
⟨60,.initial (.switch [0,1,2,4] [(0,2),(0,4),(1,2),(1,4)])⟩,
⟨61,.initial (.switch [0,1,2,4] [(0,4),(1,2),(1,4),(2,4)])⟩,
⟨62,.initial (.switch [0,1,2,5] [(0,1),(0,2),(0,5),(1,5),(2,5)])⟩,
⟨63,.initial (.switch [0,1,2,5] [(0,1),(0,5),(1,2),(1,5),(2,5)])⟩,
⟨64,.initial (.switch [0,1,2,5] [(0,2),(0,5),(1,2),(1,5),(2,5)])⟩
]
def entries4 : List (Entry 8) := [
⟨65,.initial (.switch [0,1,2,6] [(0,1),(0,2),(0,6),(1,6),(2,6)])⟩,
⟨66,.initial (.switch [0,1,2,6] [(0,1),(0,6),(1,2),(1,6),(2,6)])⟩,
⟨67,.initial (.switch [0,1,2,6] [(0,2),(0,6),(1,2),(1,6),(2,6)])⟩,
⟨68,.initial (.switch [0,1,2,7] [(0,1),(0,2),(0,7),(1,7),(2,7)])⟩,
⟨69,.initial (.switch [0,1,2,7] [(0,1),(0,7),(1,2),(1,7),(2,7)])⟩,
⟨70,.initial (.switch [0,1,2,7] [(0,2),(0,7),(1,2),(1,7),(2,7)])⟩,
⟨71,.initial (.switch [0,1,3,4] [(0,1),(0,3),(1,4),(3,4)])⟩,
⟨72,.initial (.switch [0,1,3,4] [(0,3),(0,4),(1,3),(1,4)])⟩,
⟨73,.initial (.switch [0,1,3,5] [(0,1),(0,3),(0,5),(1,5),(3,5)])⟩,
⟨74,.initial (.switch [0,1,3,5] [(0,1),(0,5),(1,3),(1,5),(3,5)])⟩,
⟨75,.initial (.switch [0,1,3,5] [(0,3),(0,5),(1,3),(1,5),(3,5)])⟩,
⟨76,.initial (.switch [0,1,3,6] [(0,1),(0,3),(0,6),(1,6),(3,6)])⟩,
⟨77,.initial (.switch [0,1,3,6] [(0,1),(0,6),(1,3),(1,6),(3,6)])⟩,
⟨78,.initial (.switch [0,1,3,6] [(0,3),(0,6),(1,3),(1,6),(3,6)])⟩,
⟨79,.initial (.switch [0,1,3,7] [(0,1),(0,3),(0,7),(1,3),(3,7)])⟩,
⟨80,.initial (.switch [0,1,3,7] [(0,1),(0,3),(0,7),(1,7),(3,7)])⟩
]
def entries5 : List (Entry 8) := [
⟨81,.initial (.switch [0,1,3,7] [(0,1),(0,7),(1,3),(1,7),(3,7)])⟩,
⟨82,.initial (.switch [0,1,3,7] [(0,3),(0,7),(1,3),(1,7),(3,7)])⟩,
⟨83,.initial (.switch [0,1,4,5] [(0,1),(0,4),(0,5),(1,5),(4,5)])⟩,
⟨84,.initial (.switch [0,1,4,5] [(0,1),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨85,.initial (.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨86,.initial (.switch [0,1,4,6] [(0,1),(0,4),(0,6),(1,6),(4,6)])⟩,
⟨87,.initial (.switch [0,1,4,6] [(0,1),(0,6),(1,4),(1,6),(4,6)])⟩,
⟨88,.initial (.switch [0,1,4,6] [(0,4),(0,6),(1,4),(1,6),(4,6)])⟩,
⟨89,.initial (.switch [0,1,4,7] [(0,1),(0,4),(0,7),(1,7),(4,7)])⟩,
⟨90,.initial (.switch [0,1,4,7] [(0,1),(0,7),(1,4),(1,7),(4,7)])⟩,
⟨91,.initial (.switch [0,1,4,7] [(0,4),(0,7),(1,4),(1,7),(4,7)])⟩,
⟨92,.initial (.switch [0,2,3,4] [(0,2),(0,3),(2,4),(3,4)])⟩,
⟨93,.initial (.switch [0,2,3,4] [(0,2),(0,4),(2,3),(2,4)])⟩,
⟨94,.initial (.switch [0,2,3,4] [(0,2),(0,4),(2,3),(3,4)])⟩,
⟨95,.initial (.switch [0,2,3,4] [(0,3),(0,4),(2,3),(2,4)])⟩,
⟨96,.initial (.switch [0,2,3,4] [(0,3),(0,4),(2,4),(3,4)])⟩
]
def entries6 : List (Entry 8) := [
⟨97,.initial (.switch [0,2,3,5] [(0,2),(0,3),(0,5),(2,5),(3,5)])⟩,
⟨98,.initial (.switch [0,2,3,5] [(0,2),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨99,.initial (.switch [0,2,3,5] [(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨100,.initial (.switch [0,2,3,6] [(0,2),(0,3),(0,6),(2,6),(3,6)])⟩,
⟨101,.initial (.switch [0,2,3,6] [(0,2),(0,6),(2,3),(2,6),(3,6)])⟩,
⟨102,.initial (.switch [0,2,3,6] [(0,3),(0,6),(2,3),(2,6),(3,6)])⟩,
⟨103,.initial (.switch [0,2,3,7] [(0,2),(0,3),(0,7),(2,3),(3,7)])⟩,
⟨104,.initial (.switch [0,2,3,7] [(0,2),(0,3),(0,7),(2,7),(3,7)])⟩,
⟨105,.initial (.switch [0,2,3,7] [(0,2),(0,7),(2,3),(2,7),(3,7)])⟩,
⟨106,.initial (.switch [0,2,3,7] [(0,3),(0,7),(2,3),(2,7),(3,7)])⟩,
⟨107,.initial (.switch [0,2,4,5] [(0,2),(0,4),(0,5),(2,5),(4,5)])⟩,
⟨108,.initial (.switch [0,2,4,5] [(0,2),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨109,.initial (.switch [0,2,4,5] [(0,4),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨110,.initial (.switch [0,2,4,6] [(0,2),(0,4),(0,6),(2,6),(4,6)])⟩,
⟨111,.initial (.switch [0,2,4,6] [(0,2),(0,6),(2,4),(2,6),(4,6)])⟩,
⟨112,.initial (.switch [0,2,4,6] [(0,4),(0,6),(2,4),(2,6),(4,6)])⟩
]
def entries7 : List (Entry 8) := [
⟨113,.initial (.switch [0,2,4,7] [(0,2),(0,4),(0,7),(2,4),(2,7)])⟩,
⟨114,.initial (.switch [0,2,4,7] [(0,2),(0,4),(0,7),(2,4),(4,7)])⟩,
⟨115,.initial (.switch [0,2,4,7] [(0,2),(0,4),(0,7),(2,7),(4,7)])⟩,
⟨116,.initial (.switch [0,2,4,7] [(0,2),(0,7),(2,4),(2,7),(4,7)])⟩,
⟨117,.initial (.switch [0,2,4,7] [(0,4),(0,7),(2,4),(2,7),(4,7)])⟩,
⟨118,.initial (.switch [0,3,4,5] [(0,3),(0,4),(0,5),(3,5),(4,5)])⟩,
⟨119,.initial (.switch [0,3,4,5] [(0,3),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨120,.initial (.switch [0,3,4,5] [(0,4),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨121,.initial (.switch [0,3,4,6] [(0,3),(0,4),(0,6),(3,6),(4,6)])⟩,
⟨122,.initial (.switch [0,3,4,6] [(0,3),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨123,.initial (.switch [0,3,4,6] [(0,4),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨124,.initial (.switch [0,3,4,7] [(0,3),(0,4),(0,7),(3,7),(4,7)])⟩,
⟨125,.initial (.switch [0,3,4,7] [(0,3),(0,7),(3,4),(3,7),(4,7)])⟩,
⟨126,.initial (.switch [0,3,4,7] [(0,4),(0,7),(3,4),(3,7),(4,7)])⟩,
⟨127,.initial (.switch [1,2,4,7] [(1,2),(1,4),(1,7),(2,4),(2,7),(4,7)])⟩,
⟨128,.initial (.switch [1,2,4,5,7] [(1,4),(1,5),(1,7),(2,4),(2,5),(2,7),(4,5),(4,7),(5,7)])⟩
]
def entries8 : List (Entry 8) := [
⟨129,.initial (.switch [1,2,4,6,7] [(1,4),(1,6),(1,7),(2,4),(2,6),(2,7),(4,6),(4,7),(6,7)])⟩,
⟨130,.initial (.switch [1,2,5,6,7] [(1,2),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(5,6),(5,7),(6,7)])⟩,
⟨131,.initial (.switch [1,3,4,5,7] [(1,3),(1,4),(1,5),(1,7),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨132,.initial (.switch [1,3,5,6,7] [(1,3),(1,5),(1,6),(1,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨133,.initial (.switch [1,4,5,6,7] [(1,4),(1,5),(1,6),(1,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨134,.initial (.switch [2,3,5,6,7] [(2,3),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨135,.initial (.switch [2,4,5,6,7] [(2,4),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨136,.initial (.switch [3,4,5,6,7] [(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨137,.derived ⟨0,4503668347895808⟩ [.unit 34 35 false,.unit 23 18 false,.unit 27 19 false,.conflict 52]⟩,
⟨138,.derived ⟨36029381143167104,0⟩ [.unit 52 19 true,.unit 69 1 true,.unit 106 3 true,.conflict 2]⟩,
⟨139,.derived ⟨36029346783166592,4503668346847232⟩ [.unit 34 35 false,.unit 137 20 false,.unit 105 2 true,.unit 138 18 true,.unit 1 1 false,.unit 8 4 false,.conflict 48]⟩,
⟨140,.derived ⟨36029346783166592,4503633987371008⟩ [.unit 139 36 false,.unit 22 19 false,.unit 81 1 true,.unit 82 3 true,.unit 1 2 false,.unit 12 4 false,.conflict 113]⟩,
⟨141,.derived ⟨4503599627370496,103079215108⟩ [.unit 7 3 false,.unit 8 4 false,.conflict 51]⟩,
⟨142,.derived ⟨40532465374199936,34360000512⟩ [.unit 22 19 false,.unit 54 20 true,.unit 81 1 true,.unit 3 4 false,.unit 1 2 false,.conflict 50]⟩,
⟨143,.derived ⟨40533015130013824,34359738368⟩ [.unit 142 18 false,.unit 69 1 true,.unit 70 2 true,.unit 53 20 true,.unit 7 3 false,.unit 3 4 false,.conflict 96]⟩,
⟨144,.derived ⟨40532946410537088,34359738368⟩ [.unit 143 36 true,.unit 141 2 false,.unit 70 18 true,.unit 22 19 false,.unit 23 20 false,.conflict 54]⟩
]
def entries9 : List (Entry 8) := [
⟨145,.derived ⟨36029346783166592,34359738368⟩ [.unit 144 52 true,.unit 139 36 false,.unit 140 18 false,.unit 70 2 true,.unit 53 20 true,.unit 7 3 false,.unit 27 19 false,.conflict 82]⟩,
⟨146,.derived ⟨0,68719738884⟩ [.unit 23 20 false,.unit 1 1 false,.unit 8 4 false,.conflict 48]⟩,
⟨147,.derived ⟨34359738404,2883584⟩ [.unit 24 37 false,.unit 28 53 false,.conflict 98]⟩,
⟨148,.derived ⟨4503633987108896,262144⟩ [.unit 55 36 true,.unit 23 20 false,.unit 54 19 true,.unit 146 2 false,.unit 49 3 true,.unit 2 1 false,.unit 147 21 false,.unit 84 69 true,.unit 62 37 true,.conflict 38]⟩,
⟨149,.derived ⟨34360000516,0⟩ [.unit 52 19 true,.unit 49 3 true,.unit 46 1 true,.conflict 2]⟩,
⟨150,.derived ⟨262178,590295810427426177024⟩ [.unit 31 21 false,.unit 38 37 false,.conflict 63]⟩,
⟨151,.derived ⟨590295810358706700336,524288⟩ [.unit 48 1 true,.unit 2 3 false,.unit 85 21 true,.unit 118 53 true,.conflict 28]⟩,
⟨152,.derived ⟨34360000544,4503599627370496⟩ [.unit 52 19 true,.unit 149 2 true,.unit 27 20 false,.unit 53 36 true,.unit 8 4 false,.unit 48 1 true,.unit 2 3 false,.unit 151 69 true,.unit 38 37 false,.unit 42 53 false,.conflict 99]⟩,
⟨153,.derived ⟨9007233614479400,262144⟩ [.unit 49 2 true,.unit 1 1 false,.unit 99 37 true,.unit 73 21 true,.conflict 24]⟩,
⟨154,.derived ⟨34359738408,4503599627894784⟩ [.unit 27 20 false,.unit 152 18 true,.unit 49 2 true,.unit 1 1 false,.unit 153 53 true,.unit 42 69 false,.unit 28 21 false,.conflict 84]⟩,
⟨155,.derived ⟨34359738400,4503599627894784⟩ [.unit 27 20 false,.unit 154 3 true,.unit 2 1 false,.unit 12 4 false,.conflict 48]⟩,
⟨156,.derived ⟨590295810358705651762,262144⟩ [.unit 48 20 true,.unit 23 36 false,.unit 109 37 true,.unit 83 21 true,.conflict 24]⟩,
⟨157,.derived ⟨524338,4503599627632640⟩ [.unit 48 20 true,.unit 156 69 true,.unit 31 21 false,.unit 42 53 false,.conflict 74]⟩,
⟨158,.derived ⟨34359738416,590300313958333022208⟩ [.unit 152 18 true,.unit 155 19 false,.unit 157 1 true,.unit 1 2 false,.unit 93 36 true,.unit 38 37 false,.unit 42 53 false,.conflict 98]⟩,
⟨159,.derived ⟨34359738416,4503599627370496⟩ [.unit 155 19 false,.unit 152 18 true,.unit 157 1 true,.unit 1 2 false,.unit 93 36 true,.unit 137 20 false,.unit 158 69 false,.unit 85 21 true,.unit 107 37 true,.conflict 24]⟩,
⟨160,.derived ⟨34359738400,4503599627370496⟩ [.unit 152 18 true,.unit 155 19 false,.unit 159 4 true,.unit 12 3 false,.unit 49 2 true,.unit 47 1 true,.conflict 1]⟩
]
def entries10 : List (Entry 8) := [
⟨161,.derived ⟨2361183242053306286080,22⟩ [.unit 1 18 false,.unit 3 20 false,.conflict 127]⟩,
⟨162,.derived ⟨2361183241984586809344,4503633987633152⟩ [.unit 34 36 false,.unit 22 18 false,.unit 27 20 false,.conflict 127]⟩,
⟨163,.derived ⟨524328,171798953984⟩ [.unit 35 53 false,.unit 24 21 false,.conflict 75]⟩,
⟨164,.derived ⟨2361183241984586809384,4503633987108880⟩ [.unit 162 19 false,.unit 47 1 true,.unit 34 36 false,.unit 3 20 false,.unit 161 2 false,.unit 53 18 true,.unit 163 37 false,.unit 108 69 true,.unit 97 53 true,.conflict 42]⟩,
⟨165,.derived ⟨524328,590300313958334070784⟩ [.unit 31 21 false,.unit 42 53 false,.conflict 75]⟩,
⟨166,.derived ⟨2361183241984586809384,4503633987108864⟩ [.unit 162 19 false,.unit 34 36 false,.unit 164 4 false,.unit 72 20 true,.unit 165 69 false,.unit 109 37 true,.unit 118 53 true,.conflict 35]⟩,
⟨167,.derived ⟨2361183241984586809376,4503633987108864⟩ [.unit 34 36 false,.unit 166 3 true,.unit 7 2 false,.unit 12 4 false,.conflict 50]⟩,
⟨168,.derived ⟨590300313958333022260,34359738368⟩ [.unit 120 53 true,.unit 107 37 true,.conflict 35]⟩,
⟨169,.derived ⟨36,590295810427426177024⟩ [.unit 38 37 false,.unit 23 18 false,.unit 31 21 false,.conflict 64]⟩,
⟨170,.derived ⟨4503599627370548,34359738368⟩ [.unit 50 36 true,.unit 168 69 true,.unit 169 20 false,.unit 54 19 true,.unit 60 18 true,.conflict 22]⟩,
⟨171,.derived ⟨4503599627370496,103079477248⟩ [.unit 22 19 false,.unit 23 20 false,.conflict 54]⟩,
⟨172,.derived ⟨4503599627370536,9007302333956096⟩ [.unit 35 37 false,.unit 141 2 false,.unit 171 18 false,.unit 57 19 true,.unit 64 21 true,.conflict 28]⟩,
⟨173,.derived ⟨4503599627370538,590295810393065390080⟩ [.unit 47 19 true,.unit 71 20 true,.unit 22 18 false,.unit 31 21 false,.unit 73 53 true,.unit 63 37 true,.conflict 35]⟩,
⟨174,.derived ⟨4504149391573120,103079215104⟩ [.unit 141 2 false,.unit 171 18 false,.conflict 70]⟩,
⟨175,.derived ⟨4504183751311492,0⟩ [.unit 49 3 true,.unit 94 4 true,.unit 68 1 true,.unit 2 19 false,.unit 3 20 false,.conflict 54]⟩,
⟨176,.derived ⟨4504183751311488,0⟩ [.unit 55 36 true,.unit 175 2 true,.unit 146 18 false,.unit 8 4 false,.unit 52 19 true,.unit 69 1 true,.unit 51 3 true,.conflict 2]⟩
]
def entries11 : List (Entry 8) := [
⟨177,.derived ⟨4503633987108896,16⟩ [.unit 55 36 true,.unit 148 18 false,.unit 8 2 false,.conflict 149]⟩,
⟨178,.derived ⟨0,22⟩ [.unit 3 20 false,.unit 8 36 false,.unit 1 18 false,.conflict 53]⟩,
⟨179,.derived ⟨36028797027352704,4503599627370512⟩ [.unit 12 3 false,.unit 80 1 true,.unit 82 19 true,.unit 3 20 false,.unit 178 2 false,.unit 103 35 true,.unit 34 36 false,.unit 22 18 false,.conflict 53]⟩,
⟨180,.derived ⟨2361219270231841833104,68719476736⟩ [.unit 126 52 true,.unit 124 3 true,.unit 34 35 false,.unit 137 20 false,.unit 48 1 true,.unit 52 19 true,.conflict 2]⟩,
⟨181,.derived ⟨2361219270781597646992,0⟩ [.unit 117 36 true,.conflict 180]⟩,
⟨182,.derived ⟨2361219270781597384848,0⟩ [.unit 117 36 true,.unit 115 2 true,.unit 181 18 true,.conflict 146]⟩,
⟨183,.derived ⟨36029346774777984,68719738880⟩ [.unit 146 2 false,.unit 105 35 true,.unit 34 52 false,.conflict 171]⟩,
⟨184,.derived ⟨2361223773900188418176,4⟩ [.unit 125 3 true,.unit 55 35 true,.conflict 7]⟩,
⟨185,.derived ⟨2361219270781597384832,262144⟩ [.unit 182 4 true,.unit 183 36 false,.unit 116 2 true,.unit 1 1 false,.unit 184 52 true,.unit 12 3 false,.unit 106 35 true,.unit 79 19 true,.conflict 22]⟩,
⟨186,.derived ⟨2361219270850316861568,0⟩ [.unit 185 18 false,.unit 182 4 true,.unit 116 2 true,.unit 53 20 true,.unit 178 1 false,.unit 184 52 true,.unit 27 19 false,.unit 12 3 false,.conflict 47]⟩,
⟨187,.derived ⟨2361219270231849959568,68719476736⟩ [.unit 126 52 true,.unit 91 20 true,.conflict 137]⟩,
⟨188,.derived ⟨549764202624,103079215104⟩ [.unit 34 52 false,.conflict 174]⟩,
⟨189,.derived ⟨18014432869744724,0⟩ [.unit 50 36 true,.unit 101 38 true,.unit 58 18 true,.unit 39 70 false,.unit 25 22 false,.unit 23 20 false,.conflict 88]⟩,
⟨190,.derived ⟨2361219270300569436292,34360000512⟩ [.unit 114 4 true,.unit 142 52 true,.conflict 179]⟩,
⟨191,.derived ⟨2361219270231849959556,34360000512⟩ [.unit 190 36 true,.unit 34 52 false,.conflict 171]⟩,
⟨192,.derived ⟨2361219270231850483840,103079215104⟩ [.unit 81 1 true,.unit 187 4 true,.unit 34 52 false,.unit 3 20 false,.conflict 54]⟩
]
def entries12 : List (Entry 8) := [
⟨193,.derived ⟨2361219270231850483844,34359738368⟩ [.unit 191 18 false,.unit 81 1 true,.unit 192 36 false,.unit 114 4 true,.unit 53 20 true,.conflict 3]⟩,
⟨194,.derived ⟨2361219270231849959556,34359738376⟩ [.unit 191 18 false,.unit 193 19 true,.unit 46 1 true,.conflict 2]⟩,
⟨195,.derived ⟨274877906948,18014398510006280⟩ [.unit 14 6 false,.unit 2 1 false,.unit 29 22 false,.conflict 65]⟩,
⟨196,.derived ⟨36029346783166600,0⟩ [.unit 145 35 false,.conflict 106]⟩,
⟨197,.derived ⟨8,4503599628419088⟩ [.unit 3 1 false,.unit 27 19 false,.conflict 47]⟩,
⟨198,.derived ⟨2361219270231841570952,549755813888⟩ [.unit 125 52 true,.unit 124 4 true,.unit 179 23 true,.unit 26 18 false,.unit 197 20 false,.unit 53 36 true,.unit 8 2 false,.unit 34 35 false,.conflict 49]⟩,
⟨199,.derived ⟨68720525328,0⟩ [.unit 50 2 true,.unit 61 18 true,.unit 48 1 true,.conflict 1]⟩,
⟨200,.derived ⟨549756076032,2361183241434823655440⟩ [.unit 3 1 false,.unit 18 7 false,.unit 33 23 false,.conflict 69]⟩,
⟨201,.derived ⟨2361183242053298159746,524288⟩ [.unit 69 23 true,.unit 186 55 true,.conflict 30]⟩,
⟨202,.derived ⟨4194378,34359738368⟩ [.unit 47 19 true,.unit 22 18 false,.unit 76 54 true,.unit 66 38 true,.conflict 36]⟩,
⟨203,.derived ⟨4504218102661128,10141204801825835211973626691584⟩ [.unit 51 4 true,.unit 3 1 false,.unit 47 19 true,.unit 55 35 true,.unit 22 18 false,.unit 200 71 false,.unit 201 7 true,.unit 21 6 false,.unit 202 22 true,.unit 29 54 false,.unit 32 70 false,.conflict 122]⟩,
⟨204,.derived ⟨4504149383184392,10141204801825835211973626691584⟩ [.unit 51 4 true,.unit 3 1 false,.unit 203 36 true,.unit 8 2 false,.unit 23 18 false,.conflict 46]⟩,
⟨205,.derived ⟨22517998136852556,0⟩ [.unit 92 36 true,.unit 122 70 true,.unit 100 38 true,.conflict 39]⟩,
⟨206,.derived ⟨4503599627370572,524288⟩ [.unit 49 35 true,.unit 22 18 false,.unit 205 54 true,.unit 36 38 false,.unit 29 22 false,.conflict 67]⟩,
⟨207,.derived ⟨4504149383184392,10141204801825835211973625643008⟩ [.unit 51 4 true,.unit 204 20 false,.unit 71 1 true,.unit 54 19 true,.unit 178 2 false,.unit 49 35 true,.unit 92 36 true,.unit 206 6 true,.unit 21 7 false,.unit 188 23 true,.unit 104 55 true,.conflict 30]⟩,
⟨208,.derived ⟨549755814028,4503599627370496⟩ [.unit 49 35 true,.unit 34 36 false,.unit 104 55 true,.unit 116 71 true,.conflict 44]⟩
]
def entries13 : List (Entry 8) := [
⟨209,.derived ⟨1048590,4503599627370496⟩ [.unit 49 35 true,.unit 59 36 true,.conflict 34]⟩,
⟨210,.derived ⟨26,4503599627370496⟩ [.unit 47 19 true,.unit 48 20 true,.conflict 27]⟩,
⟨211,.derived ⟨549755814040,4503599628419072⟩ [.unit 137 36 false,.unit 117 71 true,.unit 33 23 false,.unit 44 55 false,.conflict 196]⟩,
⟨212,.derived ⟨549755814036,4503668347109376⟩ [.unit 183 55 true,.unit 115 71 true,.conflict 44]⟩,
⟨213,.derived ⟨144,4504149384232968⟩ [.unit 137 36 false,.unit 27 19 false,.unit 50 2 true,.unit 7 35 false,.unit 52 18 true,.unit 26 23 false,.unit 1 1 false,.unit 81 55 true,.unit 89 71 true,.conflict 44]⟩,
⟨214,.derived ⟨144,4504149383184392⟩ [.unit 213 20 false,.unit 48 1 true,.unit 199 36 true,.unit 2 19 false,.unit 40 71 false,.unit 34 35 false,.unit 91 23 true,.unit 52 18 true,.conflict 26]⟩,
⟨215,.derived ⟨4503599628419088,8⟩ [.unit 48 1 true,.unit 54 19 true,.conflict 2]⟩,
⟨216,.derived ⟨2361187745034449977490,524288⟩ [.unit 126 55 true,.unit 89 23 true,.conflict 30]⟩,
⟨217,.derived ⟨4503668346847248,8⟩ [.unit 55 35 true,.unit 50 2 true,.conflict 7]⟩,
⟨218,.derived ⟨4504183742922752,2361183241434822606864⟩ [.unit 18 7 false,.unit 55 36 true,.unit 176 23 true,.unit 8 2 false,.unit 33 20 false,.unit 105 55 true,.unit 54 19 true,.conflict 30]⟩,
⟨219,.derived ⟨0,34360262664⟩ [.unit 7 2 false,.unit 2 1 false,.unit 22 18 false,.conflict 46]⟩,
⟨220,.derived ⟨549755813888,2361183241434822606872⟩ [.unit 12 52 false,.unit 18 7 false,.unit 218 35 true,.unit 7 2 false,.unit 219 19 false,.unit 54 20 true,.unit 3 1 false,.unit 33 23 false,.conflict 68]⟩,
⟨221,.derived ⟨2361183241469182345344,549755813912⟩ [.unit 12 52 false,.unit 55 36 true,.unit 8 2 false,.unit 149 18 true,.unit 26 23 false,.unit 23 20 false,.unit 90 1 true,.unit 54 19 true,.conflict 2]⟩,
⟨222,.derived ⟨2361183241434822606976,549755813912⟩ [.unit 12 52 false,.unit 221 35 true,.unit 37 55 false,.unit 7 2 false,.unit 219 19 false,.unit 194 23 true,.unit 54 20 true,.unit 26 18 false,.unit 3 1 false,.conflict 46]⟩,
⟨223,.derived ⟨40532396646858880,2361183241434822606864⟩ [.unit 54 20 true,.unit 3 1 false,.unit 33 23 false,.conflict 81]⟩,
⟨224,.derived ⟨40532465365811328,2361183241434822606864⟩ [.unit 55 35 true,.unit 223 19 true,.unit 22 18 false,.unit 219 3 false,.unit 53 20 true,.unit 3 1 false,.unit 33 23 false,.conflict 80]⟩
]
def entries14 : List (Entry 8) := [
⟨225,.derived ⟨4503668346847248,0⟩ [.unit 51 3 true,.conflict 217]⟩,
⟨226,.derived ⟨4503599627370496,2361183241984578420736⟩ [.unit 40 36 false,.unit 55 35 true,.unit 37 55 false,.unit 225 4 true,.unit 18 7 false,.conflict 224]⟩,
⟨227,.derived ⟨4503599627370624,549755813904⟩ [.unit 226 71 false,.unit 222 3 false,.unit 198 55 true,.unit 37 35 false,.unit 49 2 true,.unit 55 36 true,.conflict 8]⟩,
⟨228,.derived ⟨4503599627370624,549755813888⟩ [.unit 226 71 false,.unit 227 4 false,.unit 51 3 true,.unit 215 20 true,.unit 126 55 true,.unit 225 36 true,.unit 23 18 false,.unit 37 35 false,.unit 52 19 true,.unit 216 1 true,.conflict 2]⟩,
⟨229,.derived ⟨4503874505277524,0⟩ [.unit 51 3 true,.unit 215 20 true,.unit 225 36 true,.unit 110 70 true,.unit 23 18 false,.unit 32 22 false,.conflict 67]⟩,
⟨230,.derived ⟨4,68720525328⟩ [.unit 3 1 false,.unit 23 18 false,.conflict 46]⟩,
⟨231,.derived ⟨274877907012,524296⟩ [.unit 219 35 false,.unit 195 54 false,.conflict 101]⟩,
⟨232,.derived ⟨4503874505277508,524288⟩ [.unit 231 3 false,.conflict 206]⟩,
⟨233,.derived ⟨4503874505277508,0⟩ [.unit 229 4 true,.unit 232 19 false,.unit 54 20 true,.unit 3 1 false,.unit 230 36 false,.unit 65 22 true,.unit 111 70 true,.conflict 32]⟩,
⟨234,.derived ⟨4503599627370496,10141204801825835212523381456896⟩ [.unit 41 38 false,.unit 228 7 true,.unit 21 6 false,.unit 11 2 false,.conflict 233]⟩,
⟨235,.derived ⟨524358,274877906944⟩ [.unit 46 18 true,.unit 56 35 true,.unit 25 22 false,.unit 36 54 false,.conflict 77]⟩,
⟨236,.derived ⟨4503599627370580,0⟩ [.unit 233 38 true,.unit 225 36 true,.unit 94 35 true,.unit 39 70 false,.unit 36 54 false,.conflict 123]⟩,
⟨237,.derived ⟨4503599627370564,1048576⟩ [.unit 236 4 true,.unit 233 38 true,.unit 3 1 false,.unit 230 36 false,.unit 46 18 true,.unit 235 19 true,.unit 55 35 true,.conflict 22]⟩,
⟨238,.derived ⟨4503599627370564,8⟩ [.unit 233 38 true,.unit 237 20 false,.unit 54 19 true,.unit 219 35 false,.unit 2 1 false,.unit 55 36 true,.unit 149 18 true,.unit 39 70 false,.unit 25 22 false,.conflict 87]⟩,
⟨239,.derived ⟨4504149383184516,524296⟩ [.unit 219 35 false,.unit 176 23 true,.unit 105 55 true,.conflict 30]⟩,
⟨240,.derived ⟨4503633987108868,1048576⟩ [.unit 55 36 true,.unit 94 4 true,.conflict 230]⟩
]
def entries15 : List (Entry 8) := [
⟨241,.derived ⟨4504149383184516,68720525312⟩ [.unit 240 35 true,.unit 174 23 true,.unit 230 4 false,.unit 33 71 false,.conflict 115]⟩,
⟨242,.derived ⟨4504149383184516,8⟩ [.unit 239 19 false,.unit 54 20 true,.unit 241 36 false,.unit 116 71 true,.unit 225 4 true,.conflict 220]⟩,
⟨243,.derived ⟨4503599627370500,10141204801825835211973625643008⟩ [.unit 234 39 false,.unit 207 3 true,.unit 238 6 true,.unit 21 7 false,.conflict 242]⟩,
⟨244,.derived ⟨4504183742922898,1572864⟩ [.unit 176 23 true,.unit 216 71 true,.conflict 33]⟩,
⟨245,.derived ⟨1180596124317038674002,524288⟩ [.unit 123 54 true,.unit 86 22 true,.conflict 29]⟩,
⟨246,.derived ⟨4504149383184384,10141204801825835211973625643008⟩ [.unit 207 3 true,.unit 243 2 true,.unit 7 35 false,.unit 55 36 true,.unit 8 4 false,.unit 146 18 false,.unit 215 20 true,.unit 52 19 true,.unit 2 1 false,.unit 244 7 true,.unit 21 6 false,.unit 245 70 true,.unit 39 38 false,.unit 32 22 false,.conflict 66]⟩,
⟨247,.derived ⟨4503599627370496,10141204801825835211973625643008⟩ [.unit 234 39 false,.conflict 246]⟩,
⟨248,.derived ⟨0,4503599627894792⟩ [.unit 12 4 false,.unit 27 20 false,.unit 2 1 false,.conflict 48]⟩,
⟨249,.derived ⟨524354,1180596124317039722496⟩ [.unit 43 54 false,.unit 32 22 false,.conflict 77]⟩,
⟨250,.derived ⟨64,4503599627370508⟩ [.unit 12 4 false,.unit 7 35 false,.unit 248 19 false,.unit 52 18 true,.unit 1 1 false,.unit 146 36 false,.unit 48 20 true,.unit 249 70 false,.unit 112 38 true,.unit 86 22 true,.conflict 25]⟩,
⟨251,.derived ⟨1180591620786130780248,34359738368⟩ [.unit 121 54 true,.unit 112 38 true,.conflict 36]⟩,
⟨252,.derived ⟨524352,4503599627370500⟩ [.unit 250 3 false,.unit 47 1 true,.unit 178 4 false,.unit 1 18 false,.unit 72 20 true,.unit 52 35 true,.unit 137 36 false,.unit 251 70 true,.unit 43 54 false,.unit 32 22 false,.conflict 78]⟩,
⟨253,.derived ⟨72,1180596124385758150656⟩ [.unit 34 35 false,.unit 43 54 false,.unit 39 38 false,.conflict 102]⟩,
⟨254,.derived ⟨88,4503599627894784⟩ [.unit 27 20 false,.unit 199 36 true,.unit 253 70 false,.unit 121 54 true,.unit 88 22 true,.conflict 29]⟩,
⟨255,.derived ⟨72,4980736⟩ [.unit 22 35 false,.unit 29 54 false,.unit 25 38 false,.conflict 102]⟩,
⟨256,.derived ⟨64,4503599627370500⟩ [.unit 250 3 false,.unit 252 19 true,.unit 27 20 false,.unit 254 4 true,.unit 178 1 false,.unit 8 36 false,.unit 53 18 true,.unit 255 22 false,.unit 87 70 true,.unit 76 54 true,.conflict 43]⟩
]
def entries16 : List (Entry 8) := [
⟨257,.derived ⟨549756862616,4503599627894784⟩ [.unit 199 36 true,.unit 34 35 false,.unit 106 55 true,.unit 44 71 false,.unit 30 23 false,.conflict 91]⟩,
⟨258,.derived ⟨549756862600,4503599627894788⟩ [.unit 257 4 true,.unit 178 1 false,.unit 8 36 false,.unit 53 18 true,.unit 22 35 false,.unit 106 55 true,.unit 44 71 false,.unit 30 23 false,.conflict 90]⟩,
⟨259,.derived ⟨549756862600,4503599627370500⟩ [.unit 258 19 false,.unit 47 1 true,.unit 72 4 true,.conflict 178]⟩,
⟨260,.derived ⟨549755814024,4503599627370500⟩ [.unit 259 20 true,.unit 197 4 false,.conflict 211]⟩,
⟨261,.derived ⟨549755814016,4503599627370500⟩ [.unit 260 3 true,.unit 12 4 false,.unit 7 35 false,.unit 248 19 false,.unit 52 18 true,.unit 1 1 false,.unit 146 36 false,.unit 48 20 true,.unit 117 71 true,.unit 44 55 false,.unit 33 23 false,.conflict 81]⟩,
⟨262,.derived ⟨549755813888,10141204801825835211973625643012⟩ [.unit 247 52 true,.unit 256 6 true,.unit 21 7 false,.conflict 261]⟩,
⟨263,.derived ⟨549755814036,4503668346847232⟩ [.unit 212 18 false,.unit 137 20 false,.conflict 60]⟩,
⟨264,.derived ⟨549755814020,4503599627370496⟩ [.unit 208 3 true,.unit 12 4 false,.unit 113 36 true,.conflict 263]⟩,
⟨265,.derived ⟨84,4503599627370496⟩ [.unit 50 36 true,.unit 34 35 false,.unit 137 20 false,.unit 49 3 true,.unit 149 18 true,.unit 248 19 false,.unit 189 54 true,.unit 43 70 false,.unit 110 38 true,.unit 88 22 true,.conflict 25]⟩,
⟨266,.derived ⟨549755813888,10141204801825835211973625643008⟩ [.unit 247 52 true,.unit 262 2 false,.unit 264 7 true,.unit 21 6 false,.unit 265 4 true,.unit 12 3 false,.unit 197 20 false,.unit 18 71 false,.unit 49 35 true,.unit 209 1 true,.unit 34 36 false,.unit 6 23 false,.unit 53 18 true,.unit 162 19 false,.unit 167 5 true,.unit 16 69 false,.unit 20 87 false,.unit 4 21 false,.unit 128 37 true,.unit 35 53 false,.unit 131 55 true,.unit 45 54 false,.unit 100 38 true,.unit 78 22 true,.conflict 25]⟩,
⟨267,.derived ⟨0,10141204801825835211973625643136⟩ [.unit 266 39 true,.unit 41 38 false,.unit 247 52 true,.unit 21 6 false,.unit 11 2 false,.unit 265 4 true,.unit 12 3 false,.unit 49 35 true,.unit 100 54 true,.unit 34 36 false,.unit 43 70 false,.conflict 111]⟩,
⟨268,.derived ⟨4,10141204801825835211973625643024⟩ [.unit 267 7 false,.unit 266 39 true,.unit 247 52 true,.unit 12 3 false,.unit 197 20 false,.unit 49 35 true,.unit 37 55 false,.unit 34 36 false,.unit 179 23 true,.unit 53 18 true,.conflict 26]⟩,
⟨269,.derived ⟨4,10141204801825835211973625643008⟩ [.unit 267 7 false,.unit 266 39 true,.unit 247 52 true,.unit 268 4 false,.unit 50 36 true,.unit 214 3 false,.unit 34 35 false,.conflict 49]⟩,
⟨270,.derived ⟨16,10141204801825835212042345119744⟩ [.unit 269 2 true,.unit 247 52 true,.unit 266 39 true,.unit 267 7 false,.unit 214 3 false,.unit 210 1 true,.unit 1 18 false,.unit 40 71 false,.unit 34 35 false,.unit 137 20 false,.unit 180 55 true,.unit 91 23 true,.unit 52 19 true,.conflict 30]⟩,
⟨271,.derived ⟨16,10141204801825835211973625643008⟩ [.unit 269 2 true,.unit 267 7 false,.unit 266 39 true,.unit 247 52 true,.unit 214 3 false,.unit 210 1 true,.unit 1 18 false,.unit 270 36 false,.unit 95 35 true,.unit 53 20 true,.unit 37 55 false,.unit 27 19 false,.unit 124 71 true,.unit 82 23 true,.conflict 33]⟩,
⟨272,.derived ⟨0,10141204801825835211973625643008⟩ [.unit 247 52 true,.unit 266 39 true,.unit 267 7 false,.unit 269 2 true,.unit 271 4 true,.unit 12 3 false,.unit 197 20 false,.unit 178 1 false,.unit 8 36 false,.unit 53 18 true,.unit 26 23 false,.unit 80 55 true,.unit 90 71 true,.conflict 44]⟩
]
def entries17 : List (Entry 8) := [
⟨273,.derived ⟨8388736,4504149383184400⟩ [.unit 12 3 false,.unit 197 20 false,.unit 179 55 true,.unit 37 35 false,.unit 44 71 false,.unit 49 2 true,.unit 90 1 true,.conflict 178]⟩,
⟨274,.derived ⟨128,4504149383184400⟩ [.unit 12 3 false,.unit 197 20 false,.unit 273 23 true,.unit 26 18 false,.unit 53 36 true,.unit 8 2 false,.unit 34 35 false,.conflict 49]⟩,
⟨275,.derived ⟨34359738496,4504149383184384⟩ [.unit 274 4 false,.unit 214 3 false,.unit 210 1 true,.unit 49 2 true,.unit 95 36 true,.unit 1 18 false,.unit 40 71 false,.unit 137 20 false,.unit 52 19 true,.unit 180 55 true,.unit 91 23 true,.conflict 30]⟩,
⟨276,.derived ⟨144,4504149383184384⟩ [.unit 214 3 false,.unit 275 35 true,.unit 37 55 false,.unit 34 36 false,.unit 124 71 true,.unit 199 20 true,.unit 33 23 false,.unit 27 19 false,.conflict 82]⟩,
⟨277,.derived ⟨128,4504149383184384⟩ [.unit 274 4 false,.conflict 276]⟩,
⟨278,.derived ⟨549755814016,4503599627370496⟩ [.unit 261 2 false,.conflict 264]⟩,
⟨279,.derived ⟨128,4503599627370496⟩ [.unit 277 39 false,.conflict 278]⟩,
⟨280,.derived ⟨20,4503599627370496⟩ [.unit 272 103 false,.unit 279 7 true,.unit 50 36 true,.unit 265 6 true,.unit 34 35 false,.unit 137 20 false,.unit 49 3 true,.unit 160 5 true,.unit 48 1 true,.unit 15 55 false,.unit 248 19 false,.unit 14 54 false,.unit 13 53 false,.unit 19 86 false,.unit 20 87 false,.unit 4 21 false,.unit 6 23 false,.unit 5 22 false,.conflict 132]⟩,
⟨281,.derived ⟨154744866093913969194434560,114⟩ [.unit 272 103 false,.unit 4 21 false,.unit 16 69 false,.unit 17 70 false,.unit 5 22 false,.unit 19 86 false,.conflict 133]⟩,
⟨282,.derived ⟨549760008196,4503599627370496⟩ [.unit 272 103 false,.unit 280 4 true,.unit 12 3 false,.unit 197 20 false,.unit 279 7 true,.unit 18 71 false,.unit 209 1 true,.unit 6 23 false,.unit 49 35 true,.unit 167 5 true,.unit 20 87 false,.unit 281 6 false,.unit 162 19 false,.unit 34 36 false,.unit 78 54 true,.unit 36 38 false,.unit 43 70 false,.conflict 129]⟩,
⟨283,.derived ⟨549755813892,4503599627370496⟩ [.unit 279 7 true,.unit 280 4 true,.unit 12 3 false,.unit 197 20 false,.unit 18 71 false,.unit 49 35 true,.unit 209 1 true,.unit 34 36 false,.unit 6 23 false,.unit 53 18 true,.unit 167 5 true,.unit 20 87 false,.unit 281 6 false,.unit 282 22 true,.unit 25 38 false,.unit 100 54 true,.unit 111 70 true,.conflict 43]⟩,
⟨284,.derived ⟨68720525312,34359738372⟩ [.unit 7 3 false,.unit 199 4 true,.unit 53 18 true,.unit 178 1 false,.unit 22 19 false,.conflict 47]⟩,
⟨285,.derived ⟨549755813888,230⟩ [.unit 272 103 false,.unit 5 22 false,.unit 1 18 false,.unit 6 23 false,.unit 10 38 false,.unit 9 37 false,.unit 20 87 false,.unit 4 21 false,.unit 19 86 false,.conflict 130]⟩,
⟨286,.derived ⟨549755813888,4503633987108864⟩ [.unit 283 2 true,.unit 256 6 true,.unit 279 7 true,.unit 34 36 false,.unit 7 3 false,.unit 284 20 true,.unit 27 19 false,.unit 197 4 false,.unit 47 1 true,.unit 285 5 false,.unit 165 69 false,.unit 109 37 true,.unit 118 53 true,.conflict 35]⟩,
⟨287,.derived ⟨549755813888,244⟩ [.unit 272 103 false,.unit 19 86 false,.unit 20 87 false,.unit 9 37 false,.unit 10 38 false,.unit 18 71 false,.unit 8 36 false,.unit 17 70 false,.unit 16 69 false,.conflict 135]⟩,
⟨288,.derived ⟨549755813888,4503599627370496⟩ [.unit 272 103 false,.unit 279 7 true,.unit 283 2 true,.unit 256 6 true,.unit 10 38 false,.unit 286 35 false,.unit 160 5 true,.unit 9 37 false,.unit 20 87 false,.unit 19 86 false,.unit 285 1 false,.unit 287 4 false,.unit 210 3 true,.unit 15 55 false,.unit 14 54 false,.unit 13 53 false,.conflict 134]⟩
]
def entries18 : List (Entry 8) := [
⟨289,.derived ⟨0,4503599627370592⟩ [.unit 279 7 true,.unit 288 39 true,.unit 11 2 false,.unit 280 4 true,.unit 12 3 false,.unit 197 20 false,.unit 209 1 true,.unit 6 23 false,.unit 18 71 false,.unit 20 87 false,.conflict 281]⟩,
⟨290,.derived ⟨32,4503599627370496⟩ [.unit 279 7 true,.unit 288 39 true,.unit 11 2 false,.unit 280 4 true,.unit 12 3 false,.unit 49 35 true,.unit 197 20 false,.unit 34 36 false,.unit 53 18 true,.unit 22 19 false,.unit 163 37 false,.unit 97 53 true,.unit 108 69 true,.conflict 42]⟩,
⟨291,.derived ⟨274877906944,4503599627370496⟩ [.unit 290 5 true,.unit 289 6 false,.unit 279 7 true,.unit 288 39 true,.unit 11 2 false,.unit 280 4 true,.unit 12 3 false,.unit 49 35 true,.unit 34 36 false,.unit 100 54 true,.unit 111 70 true,.conflict 43]⟩,
⟨292,.derived ⟨4,4503599627370496⟩ [.unit 280 4 true,.unit 12 3 false,.unit 197 20 false,.unit 49 35 true,.unit 34 36 false,.unit 53 18 true,.unit 22 19 false,.unit 290 5 true,.unit 289 6 false,.unit 291 38 true,.unit 25 22 false,.unit 36 54 false,.conflict 78]⟩,
⟨293,.derived ⟨0,4503599627370496⟩ [.unit 279 7 true,.unit 288 39 true,.unit 11 2 false,.conflict 292]⟩,
⟨294,.derived ⟨68,0⟩ [.unit 293 52 false,.unit 237 20 false,.unit 238 3 false,.unit 54 19 true,.conflict 206]⟩,
⟨295,.derived ⟨72,0⟩ [.unit 293 52 false,.unit 294 2 true,.unit 51 4 true,.unit 178 1 false,.unit 8 36 false,.unit 71 20 true,.unit 47 19 true,.unit 55 35 true,.unit 202 22 true,.unit 29 54 false,.unit 32 70 false,.conflict 122]⟩,
⟨296,.derived ⟨64,0⟩ [.unit 293 52 false,.unit 294 2 true,.unit 295 3 true,.unit 7 35 false,.unit 55 36 true,.unit 8 4 false,.unit 146 18 false,.unit 215 20 true,.unit 52 19 true,.unit 2 1 false,.unit 245 70 true,.unit 39 38 false,.unit 32 22 false,.conflict 66]⟩,
⟨297,.derived ⟨0,172⟩ [.unit 296 6 true,.unit 272 103 false,.unit 19 86 false,.unit 13 53 false,.unit 9 37 false,.unit 14 54 false,.unit 7 35 false,.unit 10 38 false,.unit 11 39 false,.unit 15 55 false,.unit 20 87 false,.conflict 134]⟩,
⟨298,.derived ⟨34359738514,1572864⟩ [.unit 293 52 false,.unit 228 39 false,.conflict 244]⟩,
⟨299,.derived ⟨0,12⟩ [.unit 293 52 false,.unit 7 35 false,.unit 55 36 true,.unit 8 4 false,.unit 146 18 false,.unit 215 20 true,.unit 52 19 true,.unit 2 1 false,.unit 298 7 true,.unit 297 5 false,.unit 150 69 false,.unit 120 53 true,.unit 83 21 true,.conflict 28]⟩,
⟨300,.derived ⟨32,4⟩ [.unit 293 52 false,.unit 299 3 false,.unit 51 4 true,.unit 8 36 false,.unit 55 35 true,.unit 178 1 false,.unit 47 19 true,.unit 22 18 false,.unit 173 69 false,.unit 119 53 true,.unit 35 37 false,.unit 28 21 false,.conflict 63]⟩,
⟨301,.derived ⟨0,132⟩ [.unit 293 52 false,.unit 296 6 true,.unit 300 5 true,.unit 299 3 false,.unit 51 4 true,.unit 11 39 false,.conflict 287]⟩,
⟨302,.derived ⟨0,4⟩ [.unit 293 52 false,.unit 299 3 false,.unit 51 4 true,.unit 178 1 false,.unit 8 36 false,.unit 71 20 true,.unit 47 19 true,.unit 55 35 true,.unit 22 18 false,.unit 301 7 false,.unit 228 39 false,.unit 200 71 false,.conflict 201]⟩,
⟨303,.derived ⟨549755814024,0⟩ [.unit 293 52 false,.unit 302 2 false,.unit 104 55 true,.unit 51 4 true,.unit 92 36 true,.unit 49 35 true,.unit 230 20 false,.unit 174 23 true,.unit 54 19 true,.conflict 30]⟩,
⟨304,.derived ⟨549755814016,0⟩ [.unit 293 52 false,.unit 302 2 false,.unit 242 3 false,.conflict 303]⟩
]
def entries19 : List (Entry 8) := [
⟨305,.derived ⟨128,0⟩ [.unit 293 52 false,.unit 228 39 false,.conflict 304]⟩,
⟨306,.derived ⟨8,32⟩ [.unit 302 2 false,.unit 293 52 false,.unit 305 7 true,.unit 296 6 true,.unit 20 87 false,.unit 51 4 true,.unit 92 36 true,.unit 18 71 false,.unit 230 20 false,.unit 71 1 true,.unit 6 23 false,.conflict 281]⟩,
⟨307,.derived ⟨16,32⟩ [.unit 293 52 false,.unit 302 2 false,.unit 305 7 true,.unit 296 6 true,.unit 272 103 false,.unit 306 3 true,.unit 15 55 false,.unit 13 53 false,.unit 14 54 false,.unit 20 87 false,.unit 19 86 false,.unit 215 20 true,.unit 225 36 true,.unit 94 35 true,.unit 23 18 false,.unit 219 19 false,.unit 46 1 true,.unit 6 23 false,.unit 5 22 false,.unit 4 21 false,.conflict 132]⟩,
⟨308,.derived ⟨0,32⟩ [.unit 296 6 true,.unit 305 7 true,.unit 272 103 false,.unit 293 52 false,.unit 19 86 false,.unit 20 87 false,.unit 306 3 true,.unit 14 54 false,.unit 13 53 false,.unit 15 55 false,.unit 307 4 true,.unit 17 70 false,.unit 16 69 false,.unit 18 71 false,.conflict 136]⟩,
⟨309,.derived ⟨68719476736,3407872⟩ [.unit 302 2 false,.unit 308 5 false,.unit 24 37 false,.unit 31 69 false,.conflict 108]⟩,
⟨310,.derived ⟨0,24⟩ [.unit 293 52 false,.unit 302 2 false,.unit 308 5 false,.unit 177 35 true,.unit 219 19 false,.unit 54 20 true,.unit 3 1 false,.unit 230 36 false,.unit 46 18 true,.unit 309 21 false,.unit 62 37 true,.unit 74 53 true,.conflict 35]⟩,
⟨311,.derived ⟨16,0⟩ [.unit 293 52 false,.unit 302 2 false,.unit 308 5 false,.unit 94 35 true,.conflict 170]⟩,
⟨312,.derived ⟨34359738368,0⟩ [.unit 311 4 true,.unit 308 5 false,.unit 293 52 false,.conflict 177]⟩,
⟨313,.derived ⟨0,8⟩ [.unit 311 4 true,.conflict 310]⟩,
⟨314,.derived ⟨68719476736,0⟩ [.unit 313 3 false,.unit 293 52 false,.unit 302 2 false,.conflict 92]⟩,
⟨315,.derived ⟨0,9007199254740992⟩ [.unit 314 36 true,.unit 313 3 false,.unit 293 52 false,.unit 308 5 false,.unit 312 35 true,.conflict 172]⟩,
⟨316,.derived ⟨590295810358705651712,0⟩ [.unit 315 53 false,.unit 313 3 false,.unit 293 52 false,.unit 308 5 false,.conflict 119]⟩,
⟨317,.derived ⟨137438953472,0⟩ [.unit 315 53 false,.unit 308 5 false,.unit 302 2 false,.unit 313 3 false,.conflict 97]⟩,
⟨318,.derived ⟨0,0⟩ [.unit 316 69 true,.unit 317 37 true,.unit 314 36 true,.conflict 38]⟩
]
def tree : Tree 8 := (.split 161 (.split 81 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.split 65 (.bucket entries3) (.bucket entries4)))) (.split 113 (.split 97 (.bucket entries5) (.bucket entries6)) (.split 129 (.bucket entries7) (.split 145 (.bucket entries8) (.bucket entries9))))) (.split 241 (.split 193 (.split 177 (.bucket entries10) (.bucket entries11)) (.split 209 (.bucket entries12) (.split 225 (.bucket entries13) (.bucket entries14)))) (.split 273 (.split 257 (.bucket entries15) (.bucket entries16)) (.split 289 (.bucket entries17) (.split 305 (.bucket entries18) (.bucket entries19))))))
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
theorem checked15 : entries15.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked16 : entries16.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked17 : entries17.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked18 : entries18.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked19 : entries19.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD9FiveH57Seed17
end Erdos23SwitchSat
