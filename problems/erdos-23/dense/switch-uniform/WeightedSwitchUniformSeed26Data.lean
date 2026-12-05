import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH58Seed04
def weights : List ℕ := [4,3,3,2,2,1,1,1,1]
def gain (i : Fin 9) : ℕ := weights.get i
def entries0 : List (Entry 9) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 6)⟩,
⟨6,.initial (.triangle 0 1 7)⟩,
⟨7,.initial (.triangle 0 1 8)⟩,
⟨8,.initial (.triangle 0 2 3)⟩,
⟨9,.initial (.triangle 0 2 4)⟩,
⟨10,.initial (.triangle 0 2 5)⟩,
⟨11,.initial (.triangle 0 2 6)⟩,
⟨12,.initial (.triangle 0 2 7)⟩,
⟨13,.initial (.triangle 0 2 8)⟩,
⟨14,.initial (.triangle 0 3 4)⟩,
⟨15,.initial (.triangle 0 3 5)⟩,
⟨16,.initial (.triangle 0 3 6)⟩
]
def entries1 : List (Entry 9) := [
⟨17,.initial (.triangle 0 3 7)⟩,
⟨18,.initial (.triangle 0 3 8)⟩,
⟨19,.initial (.triangle 0 4 5)⟩,
⟨20,.initial (.triangle 0 4 6)⟩,
⟨21,.initial (.triangle 0 4 7)⟩,
⟨22,.initial (.triangle 0 4 8)⟩,
⟨23,.initial (.triangle 0 5 6)⟩,
⟨24,.initial (.triangle 0 5 7)⟩,
⟨25,.initial (.triangle 0 5 8)⟩,
⟨26,.initial (.triangle 0 6 7)⟩,
⟨27,.initial (.triangle 0 6 8)⟩,
⟨28,.initial (.triangle 0 7 8)⟩,
⟨29,.initial (.triangle 1 2 3)⟩,
⟨30,.initial (.triangle 1 2 4)⟩,
⟨31,.initial (.triangle 1 2 5)⟩,
⟨32,.initial (.triangle 1 2 6)⟩
]
def entries2 : List (Entry 9) := [
⟨33,.initial (.triangle 1 2 7)⟩,
⟨34,.initial (.triangle 1 2 8)⟩,
⟨35,.initial (.triangle 1 3 4)⟩,
⟨36,.initial (.triangle 1 3 5)⟩,
⟨37,.initial (.triangle 1 3 6)⟩,
⟨38,.initial (.triangle 1 3 7)⟩,
⟨39,.initial (.triangle 1 3 8)⟩,
⟨40,.initial (.triangle 1 4 5)⟩,
⟨41,.initial (.triangle 1 4 6)⟩,
⟨42,.initial (.triangle 1 4 7)⟩,
⟨43,.initial (.triangle 1 4 8)⟩,
⟨44,.initial (.triangle 1 5 6)⟩,
⟨45,.initial (.triangle 1 5 7)⟩,
⟨46,.initial (.triangle 1 5 8)⟩,
⟨47,.initial (.triangle 1 6 7)⟩,
⟨48,.initial (.triangle 1 6 8)⟩
]
def entries3 : List (Entry 9) := [
⟨49,.initial (.triangle 1 7 8)⟩,
⟨50,.initial (.triangle 2 3 4)⟩,
⟨51,.initial (.triangle 2 3 6)⟩,
⟨52,.initial (.triangle 2 3 7)⟩,
⟨53,.initial (.triangle 2 3 8)⟩,
⟨54,.initial (.triangle 2 4 5)⟩,
⟨55,.initial (.triangle 2 4 6)⟩,
⟨56,.initial (.triangle 2 4 7)⟩,
⟨57,.initial (.triangle 2 4 8)⟩,
⟨58,.initial (.triangle 2 5 8)⟩,
⟨59,.initial (.triangle 2 6 7)⟩,
⟨60,.initial (.triangle 2 6 8)⟩,
⟨61,.initial (.triangle 2 7 8)⟩,
⟨62,.initial (.triangle 3 4 5)⟩,
⟨63,.initial (.triangle 3 4 6)⟩,
⟨64,.initial (.triangle 3 4 7)⟩
]
def entries4 : List (Entry 9) := [
⟨65,.initial (.triangle 3 4 8)⟩,
⟨66,.initial (.triangle 4 5 8)⟩,
⟨67,.initial (.triangle 4 6 8)⟩,
⟨68,.initial (.triangle 4 7 8)⟩,
⟨69,.initial (.triangle 5 6 8)⟩,
⟨70,.initial (.triangle 5 7 8)⟩,
⟨71,.initial (.triangle 6 7 8)⟩,
⟨72,.initial (.switch [0,1,2] [(0,1),(0,2)])⟩,
⟨73,.initial (.switch [0,1,2] [(0,1),(1,2)])⟩,
⟨74,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨75,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨76,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨77,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨78,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨79,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨80,.initial (.switch [0,1,8] [(0,1),(0,8),(1,8)])⟩
]
def entries5 : List (Entry 9) := [
⟨81,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨82,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨83,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨84,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨85,.initial (.switch [0,2,7] [(0,2),(0,7),(2,7)])⟩,
⟨86,.initial (.switch [0,2,8] [(0,2),(0,8),(2,8)])⟩,
⟨87,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨88,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨89,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨90,.initial (.switch [0,1,2,3] [(0,3),(1,2),(1,3),(2,3)])⟩,
⟨91,.initial (.switch [0,1,3,5] [(0,3),(0,5),(1,3),(1,5),(3,5)])⟩,
⟨92,.initial (.switch [0,1,3,6] [(0,3),(0,6),(1,3),(1,6),(3,6)])⟩,
⟨93,.initial (.switch [0,1,3,7] [(0,3),(0,7),(1,3),(1,7),(3,7)])⟩,
⟨94,.initial (.switch [0,1,3,8] [(0,3),(0,8),(1,3),(1,8),(3,8)])⟩,
⟨95,.initial (.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨96,.initial (.switch [0,1,4,6] [(0,4),(0,6),(1,4),(1,6),(4,6)])⟩
]
def entries6 : List (Entry 9) := [
⟨97,.initial (.switch [0,1,4,7] [(0,4),(0,7),(1,4),(1,7),(4,7)])⟩,
⟨98,.initial (.switch [0,1,4,8] [(0,4),(0,8),(1,4),(1,8),(4,8)])⟩,
⟨99,.initial (.switch [0,2,3,5] [(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨100,.initial (.switch [0,2,3,6] [(0,3),(0,6),(2,3),(2,6),(3,6)])⟩,
⟨101,.initial (.switch [0,2,3,7] [(0,3),(0,7),(2,3),(2,7),(3,7)])⟩,
⟨102,.initial (.switch [0,2,3,8] [(0,3),(0,8),(2,3),(2,8),(3,8)])⟩,
⟨103,.initial (.switch [0,2,4,5] [(0,4),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨104,.initial (.switch [0,2,4,6] [(0,4),(0,6),(2,4),(2,6),(4,6)])⟩,
⟨105,.initial (.switch [0,2,4,7] [(0,4),(0,7),(2,4),(2,7),(4,7)])⟩,
⟨106,.initial (.switch [0,2,4,8] [(0,4),(0,8),(2,4),(2,8),(4,8)])⟩,
⟨107,.initial (.switch [0,3,5,7] [(0,3),(0,5),(0,7),(3,5),(3,7),(5,7)])⟩,
⟨108,.initial (.switch [0,3,6,7] [(0,3),(0,6),(0,7),(3,6),(3,7),(6,7)])⟩,
⟨109,.initial (.switch [0,3,6,8] [(0,3),(0,6),(0,8),(3,6),(3,8),(6,8)])⟩,
⟨110,.initial (.switch [0,3,7,8] [(0,3),(0,7),(0,8),(3,7),(3,8),(7,8)])⟩,
⟨111,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨112,.initial (.switch [0,4,5,7] [(0,4),(0,5),(0,7),(4,5),(4,7),(5,7)])⟩
]
def entries7 : List (Entry 9) := [
⟨113,.initial (.switch [0,4,6,7] [(0,4),(0,6),(0,7),(4,6),(4,7),(6,7)])⟩,
⟨114,.initial (.switch [0,4,6,8] [(0,4),(0,6),(0,8),(4,6),(4,8),(6,8)])⟩,
⟨115,.initial (.switch [0,4,7,8] [(0,4),(0,7),(0,8),(4,7),(4,8),(7,8)])⟩,
⟨116,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(3,4)])⟩,
⟨117,.initial (.switch [1,2,5,6] [(1,2),(1,5),(1,6),(2,5),(2,6),(5,6)])⟩,
⟨118,.initial (.switch [1,2,5,7] [(1,2),(1,5),(1,7),(2,5),(2,7),(5,7)])⟩,
⟨119,.initial (.switch [1,2,6,7] [(1,2),(1,6),(1,7),(2,6),(2,7),(6,7)])⟩,
⟨120,.initial (.switch [1,2,6,8] [(1,2),(1,6),(1,8),(2,6),(2,8),(6,8)])⟩,
⟨121,.initial (.switch [1,2,7,8] [(1,2),(1,7),(1,8),(2,7),(2,8),(7,8)])⟩,
⟨122,.initial (.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)])⟩,
⟨123,.initial (.switch [1,3,4,7] [(1,3),(1,4),(1,7),(3,4),(3,7),(4,7)])⟩,
⟨124,.initial (.switch [1,3,4,8] [(1,3),(1,4),(1,8),(3,4),(3,8),(4,8)])⟩,
⟨125,.initial (.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨126,.initial (.switch [2,3,4,6] [(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)])⟩,
⟨127,.initial (.switch [2,3,4,7] [(2,3),(2,4),(2,7),(3,4),(3,7),(4,7)])⟩,
⟨128,.initial (.switch [2,3,4,8] [(2,3),(2,4),(2,8),(3,4),(3,8),(4,8)])⟩
]
def entries8 : List (Entry 9) := [
⟨129,.initial (.switch [0,1,5,6,7] [(0,5),(0,6),(0,7),(1,5),(1,6),(1,7),(5,6),(5,7),(6,7)])⟩,
⟨130,.initial (.switch [0,1,6,7,8] [(0,6),(0,7),(0,8),(1,6),(1,7),(1,8),(6,7),(6,8),(7,8)])⟩,
⟨131,.initial (.switch [0,2,5,6,7] [(0,5),(0,6),(0,7),(2,5),(2,6),(2,7),(5,6),(5,7),(6,7)])⟩,
⟨132,.initial (.switch [0,2,6,7,8] [(0,6),(0,7),(0,8),(2,6),(2,7),(2,8),(6,7),(6,8),(7,8)])⟩,
⟨133,.initial (.switch [1,2,3,6,7] [(1,3),(1,6),(1,7),(2,3),(2,6),(2,7),(3,6),(3,7),(6,7)])⟩,
⟨134,.initial (.switch [1,2,4,5,8] [(1,4),(1,5),(1,8),(2,4),(2,5),(2,8),(4,5),(4,8),(5,8)])⟩,
⟨135,.initial (.switch [1,3,6,7,8] [(1,3),(1,6),(1,7),(1,8),(3,6),(3,7),(3,8),(6,7),(6,8),(7,8)])⟩,
⟨136,.initial (.switch [1,4,5,6,7] [(1,4),(1,5),(1,6),(1,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨137,.initial (.switch [1,4,6,7,8] [(1,4),(1,6),(1,7),(1,8),(4,6),(4,7),(4,8),(6,7),(6,8),(7,8)])⟩,
⟨138,.initial (.switch [2,3,4,5,8] [(2,3),(2,4),(2,5),(2,8),(3,4),(3,5),(3,8),(4,5),(4,8),(5,8)])⟩,
⟨139,.initial (.switch [2,3,6,7,8] [(2,3),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(6,7),(6,8),(7,8)])⟩,
⟨140,.initial (.switch [2,4,5,6,7] [(2,4),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨141,.initial (.switch [2,4,6,7,8] [(2,4),(2,6),(2,7),(2,8),(4,6),(4,7),(4,8),(6,7),(6,8),(7,8)])⟩,
⟨142,.derived ⟨4503599627632640,34360786944⟩ [.unit 73 1 true,.unit 74 2 true,.unit 3 4 false,.unit 8 3 false,.conflict 87]⟩,
⟨143,.derived ⟨4503599627370496,68720525312⟩ [.unit 30 18 false,.unit 73 1 true,.unit 142 35 false,.unit 3 4 false,.unit 88 19 true,.unit 87 3 true,.conflict 2]⟩,
⟨144,.derived ⟨4503633987371008,68719476736⟩ [.unit 143 20 false,.unit 73 1 true,.unit 74 2 true,.unit 116 19 true,.unit 9 4 false,.unit 2 3 false,.conflict 87]⟩
]
def entries9 : List (Entry 9) := [
⟨145,.derived ⟨524288,14⟩ [.unit 1 18 false,.unit 8 35 false,.conflict 88]⟩,
⟨146,.derived ⟨20,1048576⟩ [.unit 74 18 true,.unit 82 36 true,.conflict 30]⟩,
⟨147,.derived ⟨72057594038976770,4503599627370496⟩ [.unit 73 18 true,.unit 80 24 true,.unit 76 4 true,.unit 34 40 false,.unit 14 3 false,.unit 75 19 true,.unit 102 35 true,.conflict 29]⟩,
⟨148,.derived ⟨4722366482869645213968,76561193666347010⟩ [.unit 35 19 false,.unit 146 2 true,.unit 145 3 false,.unit 1 18 false,.unit 90 35 true,.unit 53 40 false,.unit 50 36 false,.conflict 106]⟩,
⟨149,.derived ⟨4722366482869645213952,76561193666347010⟩ [.unit 148 4 true,.conflict 3]⟩,
⟨150,.derived ⟨4503599627632640,34359738372⟩ [.unit 142 20 false,.unit 8 3 false,.unit 89 36 true,.unit 87 4 true,.conflict 9]⟩,
⟨151,.derived ⟨4503599627370496,6⟩ [.unit 1 18 false,.unit 150 35 false,.unit 144 36 false,.unit 88 19 true,.unit 89 20 true,.unit 2 3 false,.unit 3 4 false,.conflict 87]⟩,
⟨152,.derived ⟨4,1048578⟩ [.unit 3 4 false,.conflict 146]⟩,
⟨153,.derived ⟨72058727909556480,2⟩ [.unit 88 19 true,.unit 102 3 true,.conflict 2]⟩,
⟨154,.derived ⟨4722366484037876580608,2⟩ [.unit 89 20 true,.unit 106 4 true,.conflict 3]⟩,
⟨155,.derived ⟨4722366483969156841728,4503599627370502⟩ [.unit 1 18 false,.unit 154 36 true,.unit 50 35 false,.unit 9 4 false,.unit 88 19 true,.unit 153 56 true,.unit 35 20 false,.unit 39 24 false,.conflict 98]⟩,
⟨156,.derived ⟨2,68719476740⟩ [.unit 73 18 true,.unit 30 20 false,.unit 9 4 false,.conflict 76]⟩,
⟨157,.derived ⟨258,1099511627776⟩ [.unit 73 18 true,.unit 80 24 true,.conflict 34]⟩,
⟨158,.derived ⟨1099528667392,2⟩ [.unit 74 2 true,.unit 151 52 true,.unit 155 72 true,.unit 65 56 false,.unit 153 35 true,.unit 8 3 false,.unit 50 36 false,.unit 94 19 true,.unit 89 20 true,.conflict 35]⟩,
⟨159,.derived ⟨1099528405248,2⟩ [.unit 86 2 true,.unit 158 18 true,.conflict 1]⟩,
⟨160,.derived ⟨0,22⟩ [.unit 1 18 false,.unit 3 20 false,.unit 9 36 false,.conflict 89]⟩
]
def entries10 : List (Entry 9) := [
⟨161,.derived ⟨48,309489732187829037881622528⟩ [.unit 58 37 false,.unit 66 69 false,.unit 57 36 false,.conflict 103]⟩,
⟨162,.derived ⟨77371842751146625886847024,5242882⟩ [.unit 5 6 false,.unit 41 70 false,.conflict 111]⟩,
⟨163,.derived ⟨0,309485009821346168238505986⟩ [.unit 58 37 false,.unit 46 24 false,.unit 4 5 false,.unit 83 2 true,.unit 151 52 true,.unit 13 8 false,.unit 160 4 false,.unit 161 72 false,.unit 98 20 true,.unit 149 56 false,.unit 35 19 false,.unit 145 3 false,.conflict 94]⟩,
⟨164,.derived ⟨10141204801825835211973625643216,13631488⟩ [.unit 41 70 false,.unit 42 71 false,.conflict 113]⟩,
⟨165,.derived ⟨10141436915583201221187488186368,1329227995784915872903808159791972358⟩ [.unit 61 39 false,.unit 1 18 false,.unit 13 8 false,.unit 160 4 false,.unit 118 23 true,.unit 117 22 true,.unit 49 24 false,.unit 6 7 false,.unit 5 6 false,.unit 164 20 false,.unit 89 36 true,.unit 98 72 true,.conflict 57]⟩,
⟨166,.derived ⟨15728640,1329248278504009256762058945901625344⟩ [.unit 70 87 false,.unit 69 86 false,.unit 71 103 false,.unit 66 69 false,.unit 67 70 false,.unit 68 71 false,.conflict 136]⟩,
⟨167,.derived ⟨0,1329248278504004534395577175768039426⟩ [.unit 70 87 false,.unit 69 86 false,.unit 71 103 false,.unit 58 37 false,.unit 60 38 false,.unit 61 39 false,.unit 163 21 false,.unit 165 2 false,.unit 74 18 true,.unit 152 20 false,.unit 85 7 true,.unit 83 5 true,.unit 84 6 true,.unit 34 24 false,.unit 28 8 false,.unit 6 23 false,.unit 5 22 false,.unit 166 72 false,.unit 98 4 true,.unit 21 71 false,.unit 19 69 false,.unit 20 70 false,.conflict 136]⟩,
⟨168,.derived ⟨1099511627780,1329248278504004534395576076256411648⟩ [.unit 70 87 false,.unit 69 86 false,.unit 71 103 false,.unit 74 18 true,.unit 86 8 true,.unit 25 5 false,.unit 27 6 false,.unit 28 7 false,.unit 83 37 true,.unit 84 38 true,.unit 85 39 true,.unit 31 21 false,.unit 32 22 false,.unit 33 23 false,.conflict 129]⟩,
⟨169,.derived ⟨14680256,1329248278504004534395576076256411650⟩ [.unit 167 40 false,.unit 168 2 true,.unit 151 52 true,.unit 70 87 false,.unit 69 86 false,.unit 71 103 false,.unit 129 5 true,.unit 25 8 false,.unit 159 24 true,.unit 155 72 true,.unit 43 20 false,.conflict 166]⟩,
⟨170,.derived ⟨10141204803006426832691041140944,8388608⟩ [.unit 96 20 true,.unit 113 71 true,.conflict 42]⟩,
⟨171,.derived ⟨0,14⟩ [.unit 145 19 true,.conflict 2]⟩,
⟨172,.derived ⟨6291648,1329248278504004534395576076256411650⟩ [.unit 167 40 false,.unit 168 2 true,.unit 171 3 false,.unit 160 4 false,.unit 151 52 true,.unit 71 103 false,.unit 169 23 true,.unit 170 70 true,.unit 63 54 false,.unit 108 55 true,.unit 92 19 true,.conflict 38]⟩,
⟨173,.derived ⟨6291456,1329248278504004534395576076256411778⟩ [.unit 167 40 false,.unit 168 2 true,.unit 151 52 true,.unit 28 8 false,.unit 6 23 false,.unit 159 24 true,.unit 155 72 true,.unit 43 20 false,.conflict 166]⟩,
⟨174,.derived ⟨6291456,1329248278504004534395576076256411650⟩ [.unit 167 40 false,.unit 168 2 true,.unit 151 52 true,.unit 173 7 false,.unit 172 6 true,.unit 27 8 false,.unit 159 24 true,.unit 155 72 true,.unit 49 23 false,.unit 43 20 false,.conflict 166]⟩,
⟨175,.derived ⟨3407928,4503599627370496⟩ [.unit 89 36 true,.unit 95 69 true,.unit 50 35 false,.unit 62 53 false,.unit 54 37 false,.conflict 99]⟩,
⟨176,.derived ⟨2097152,1329248278504004534395576076256411650⟩ [.unit 167 40 false,.unit 168 2 true,.unit 171 3 false,.unit 160 4 false,.unit 1 18 false,.unit 151 52 true,.unit 69 86 false,.unit 174 22 true,.unit 48 24 false,.unit 159 8 true,.unit 25 5 false,.unit 175 20 true,.unit 35 19 false,.unit 162 69 true,.unit 91 53 true,.conflict 62]⟩
]
def entries11 : List (Entry 9) := [
⟨177,.derived ⟨77371252455336267181195352,4503599630516226⟩ [.unit 4 5 false,.unit 40 69 false,.unit 35 19 false,.unit 162 22 false,.unit 111 70 true,.unit 92 54 true,.conflict 63]⟩,
⟨178,.derived ⟨0,1329248278504004534395576076256411650⟩ [.unit 70 87 false,.unit 69 86 false,.unit 167 40 false,.unit 168 2 true,.unit 151 52 true,.unit 1 18 false,.unit 160 4 false,.unit 171 3 false,.unit 176 21 true,.unit 46 24 false,.unit 4 5 false,.unit 159 8 true,.unit 27 6 false,.unit 28 7 false,.unit 177 20 false,.unit 89 36 true,.unit 50 35 false,.unit 88 19 true,.unit 36 53 false,.unit 99 37 true,.unit 107 55 true,.unit 54 69 false,.unit 64 71 false,.conflict 112]⟩,
⟨179,.derived ⟨0,1329248278504004534395576076258508800⟩ [.unit 178 1 false,.unit 73 18 true,.unit 70 87 false,.unit 69 86 false,.unit 71 103 false,.unit 46 24 false,.unit 31 37 false,.unit 80 8 true,.unit 25 5 false,.unit 27 6 false,.unit 28 7 false,.unit 78 22 true,.unit 79 23 true,.unit 32 38 false,.unit 33 39 false,.conflict 131]⟩,
⟨180,.derived ⟨10141436915583201221805961379840,240⟩ [.unit 21 71 false,.unit 19 69 false,.unit 20 70 false,.conflict 140]⟩,
⟨181,.derived ⟨0,1329248278504004534395576076256411648⟩ [.unit 71 103 false,.unit 69 86 false,.unit 70 87 false,.unit 178 1 false,.unit 72 2 true,.unit 156 36 false,.unit 179 21 false,.unit 77 5 true,.unit 25 8 false,.unit 10 37 false,.unit 80 24 true,.unit 157 40 false,.unit 48 22 false,.unit 49 23 false,.unit 78 6 true,.unit 79 7 true,.unit 11 38 false,.unit 12 39 false,.unit 180 4 false,.unit 76 20 true,.unit 106 72 true,.conflict 43]⟩,
⟨182,.derived ⟨258,1329248278194519524574231007531630624⟩ [.unit 72 2 true,.unit 10 37 false,.unit 156 36 false,.unit 71 103 false,.unit 80 24 true,.unit 157 40 false,.unit 48 22 false,.unit 49 23 false,.unit 78 6 true,.unit 79 7 true,.unit 23 86 false,.unit 11 38 false,.unit 24 87 false,.unit 12 39 false,.unit 180 4 false,.unit 76 20 true,.unit 106 72 true,.conflict 43]⟩,
⟨183,.derived ⟨10141204801825835211973625643218,0⟩ [.unit 79 23 true,.unit 78 22 true,.unit 76 20 true,.conflict 164]⟩,
⟨184,.derived ⟨2,4503599628419088⟩ [.unit 14 3 false,.unit 35 19 false,.conflict 75]⟩,
⟨185,.derived ⟨1180596124317038673922,4718592⟩ [.unit 73 18 true,.unit 32 38 false,.unit 72 2 true,.unit 156 36 false,.unit 29 35 false,.unit 37 54 false,.conflict 126]⟩,
⟨186,.derived ⟨2097154,1329248278194519524574231007531630592⟩ [.unit 72 2 true,.unit 156 36 false,.unit 181 88 false,.unit 71 103 false,.unit 77 5 true,.unit 10 37 false,.unit 182 8 true,.unit 27 6 false,.unit 28 7 false,.unit 13 40 false,.unit 78 22 true,.unit 48 24 false,.unit 183 4 true,.unit 22 72 false,.unit 19 69 false,.unit 134 20 true,.unit 41 70 false,.unit 184 52 false,.unit 185 19 false,.unit 75 3 true,.unit 18 56 false,.unit 15 53 false,.unit 8 35 false,.conflict 138]⟩,
⟨187,.derived ⟨10141436916173497032164667031552,13631488⟩ [.unit 41 70 false,.unit 42 71 false,.conflict 140]⟩,
⟨188,.derived ⟨5902962607186701713410,4194304⟩ [.unit 80 8 true,.unit 185 19 false,.unit 124 56 true,.unit 75 3 true,.conflict 18]⟩,
⟨189,.derived ⟨10141436917354088651988741914754,4194320⟩ [.unit 72 2 true,.unit 156 36 false,.unit 73 18 true,.unit 32 38 false,.unit 79 23 true,.unit 33 39 false,.unit 187 20 false,.unit 80 8 true,.unit 22 72 false,.unit 140 71 true,.unit 188 52 true,.unit 14 3 false,.unit 64 55 false,.unit 75 19 true,.unit 101 35 true,.conflict 29]⟩,
⟨190,.derived ⟨66,1180596124317038673936⟩ [.unit 73 18 true,.unit 78 22 true,.unit 32 38 false,.unit 14 3 false,.unit 63 54 false,.unit 75 19 true,.unit 100 35 true,.conflict 29]⟩,
⟨191,.derived ⟨590300314027052498944,2883584⟩ [.unit 31 37 false,.unit 29 35 false,.unit 36 53 false,.conflict 125]⟩,
⟨192,.derived ⟨66,1329248278194519524574231007531630592⟩ [.unit 73 18 true,.unit 186 21 true,.unit 31 37 false,.unit 72 2 true,.unit 156 36 false,.unit 71 103 false,.unit 78 22 true,.unit 44 86 false,.unit 48 24 false,.unit 32 38 false,.unit 80 8 true,.unit 28 7 false,.unit 79 23 true,.unit 183 4 true,.unit 33 39 false,.unit 45 87 false,.unit 22 72 false,.unit 131 5 true,.unit 19 69 false,.unit 187 20 false,.unit 189 70 true,.unit 190 52 false,.unit 191 19 false,.unit 124 56 true,.unit 75 3 true,.conflict 18]⟩
]
def entries12 : List (Entry 9) := [
⟨193,.derived ⟨10141204801825835211973638750210,64⟩ [.unit 72 2 true,.unit 79 7 true,.unit 12 39 false,.unit 11 38 false,.unit 75 3 true,.unit 16 54 false,.unit 17 55 false,.unit 8 35 false,.conflict 133]⟩,
⟨194,.derived ⟨590295810427425128480,2883592⟩ [.unit 31 37 false,.unit 103 4 true,.unit 191 52 true,.conflict 14]⟩,
⟨195,.derived ⟨2,1329248278194519524574231007531630592⟩ [.unit 71 103 false,.unit 72 2 true,.unit 73 18 true,.unit 156 36 false,.unit 186 21 true,.unit 192 6 true,.unit 27 8 false,.unit 11 38 false,.unit 80 24 true,.unit 157 40 false,.unit 182 5 false,.unit 48 22 false,.unit 49 23 false,.unit 193 19 true,.unit 29 35 false,.unit 39 56 false,.unit 102 3 true,.unit 16 54 false,.unit 194 69 true,.unit 40 20 false,.unit 76 4 true,.unit 147 52 false,.unit 20 70 false,.conflict 126]⟩,
⟨196,.derived ⟨10141204801825839716123008827392,20282409603651670423947251286090⟩ [.unit 151 2 false,.unit 85 7 true,.unit 6 23 false,.unit 74 18 true,.unit 27 8 false,.unit 86 40 true,.unit 34 24 false,.unit 60 38 false,.unit 152 20 false,.unit 5 22 false,.unit 16 54 false,.unit 17 55 false,.unit 2 19 false,.unit 133 35 true,.unit 122 70 true,.unit 53 56 false,.unit 67 72 false,.conflict 124]⟩,
⟨197,.derived ⟨4503599627370496,1329248278194519524574231007531630656⟩ [.unit 27 8 false,.unit 195 1 true,.unit 71 103 false,.unit 151 2 false,.unit 74 18 true,.unit 86 40 true,.unit 61 39 false,.unit 34 24 false,.unit 196 3 false,.unit 81 35 true,.unit 53 56 false,.unit 29 19 false,.conflict 94]⟩,
⟨198,.derived ⟨256,4503599627370506⟩ [.unit 171 2 false,.unit 14 4 false,.unit 74 18 true,.unit 152 20 false,.unit 86 40 true,.unit 82 36 true,.unit 34 24 false,.unit 57 72 false,.conflict 98]⟩,
⟨199,.derived ⟨268,0⟩ [.unit 74 18 true,.unit 86 40 true,.unit 81 35 true,.unit 34 24 false,.unit 29 19 false,.unit 53 56 false,.conflict 94]⟩,
⟨200,.derived ⟨618475552912,8388608⟩ [.unit 89 20 true,.unit 105 71 true,.conflict 42]⟩,
⟨201,.derived ⟨0,1329248278194519524574232107043258432⟩ [.unit 27 8 false,.unit 195 1 true,.unit 197 52 true,.unit 198 3 false,.unit 199 2 true,.unit 11 38 false,.unit 160 4 false,.unit 1 18 false,.unit 5 22 false,.unit 71 103 false,.unit 61 39 false,.unit 119 23 true,.unit 49 24 false,.unit 6 7 false,.unit 200 36 true,.unit 50 35 false,.unit 57 72 false,.unit 88 19 true,.unit 98 20 true,.conflict 35]⟩,
⟨202,.derived ⟨0,1329248278194519524574231007531630656⟩ [.unit 195 1 true,.unit 71 103 false,.unit 27 8 false,.unit 5 22 false,.unit 197 52 true,.unit 198 3 false,.unit 199 2 true,.unit 1 18 false,.unit 160 4 false,.unit 11 38 false,.unit 201 40 false,.unit 159 24 true,.unit 155 72 true,.unit 49 23 false,.unit 68 71 false,.unit 43 20 false,.unit 119 39 true,.unit 97 7 true,.conflict 12]⟩,
⟨203,.derived ⟨72,1180596124385758150656⟩ [.unit 50 35 false,.unit 55 38 false,.unit 63 54 false,.conflict 100]⟩,
⟨204,.derived ⟨1099512938496,1329248278194519524578734607159001088⟩ [.unit 195 1 true,.unit 74 2 true,.unit 171 3 false,.unit 160 4 false,.unit 202 6 false,.unit 71 103 false,.unit 89 36 true,.unit 50 35 false,.unit 88 19 true,.unit 203 70 false,.unit 96 22 true,.unit 48 24 false,.unit 37 54 false,.unit 159 8 true,.unit 28 7 false,.unit 113 71 true,.unit 108 55 true,.conflict 64]⟩,
⟨205,.derived ⟨1099511627776,1329248278194519524578734641523982340⟩ [.unit 50 36 false,.unit 195 1 true,.unit 171 3 false,.unit 160 4 false,.unit 202 6 false,.unit 71 103 false,.unit 48 24 false,.unit 41 70 false,.unit 159 8 true,.unit 104 38 true,.unit 28 7 false,.unit 51 54 false,.unit 113 71 true,.unit 108 55 true,.conflict 64]⟩,
⟨206,.derived ⟨1099511889920,1329248278194519524578734607159001088⟩ [.unit 195 1 true,.unit 74 2 true,.unit 171 3 false,.unit 160 4 false,.unit 202 6 false,.unit 204 20 true,.unit 35 19 false,.unit 88 35 true,.unit 50 36 false,.unit 205 22 false,.unit 92 54 true,.unit 63 70 false,.unit 51 38 false,.conflict 104]⟩,
⟨207,.derived ⟨274878169176,4503599628419072⟩ [.unit 35 19 false,.unit 88 35 true,.unit 50 36 false,.unit 104 70 true,.unit 41 22 false,.unit 63 54 false,.conflict 92]⟩,
⟨208,.derived ⟨274878169176,4503599627370496⟩ [.unit 207 20 false,.unit 89 36 true,.unit 50 35 false,.unit 203 70 false,.unit 88 19 true,.unit 100 54 true,.unit 96 22 true,.conflict 37]⟩
]
def entries13 : List (Entry 9) := [
⟨209,.derived ⟨262144,1329248278194519524578734607159001088⟩ [.unit 202 6 false,.unit 195 1 true,.unit 74 2 true,.unit 160 4 false,.unit 171 3 false,.unit 206 40 true,.unit 60 38 false,.conflict 208]⟩,
⟨210,.derived ⟨5242964,0⟩ [.unit 84 38 true,.unit 82 36 true,.unit 96 70 true,.conflict 55]⟩,
⟨211,.derived ⟨0,1329248278194519524578734607159001088⟩ [.unit 202 6 false,.unit 195 1 true,.unit 209 18 true,.unit 1 2 false,.unit 152 20 false,.unit 84 38 true,.unit 32 22 false,.unit 210 4 true,.unit 14 3 false,.unit 81 35 true,.unit 29 19 false,.unit 51 54 false,.conflict 92]⟩,
⟨212,.derived ⟨76,0⟩ [.unit 74 18 true,.unit 84 38 true,.unit 32 22 false,.unit 81 35 true,.unit 29 19 false,.unit 51 54 false,.conflict 92]⟩,
⟨213,.derived ⟨0,1329248278194519524574231007531630592⟩ [.unit 195 1 true,.unit 202 6 false,.unit 211 52 false,.unit 151 2 false,.unit 74 18 true,.unit 152 20 false,.unit 84 38 true,.unit 60 40 false,.unit 32 22 false,.unit 86 8 true,.unit 210 4 true,.unit 7 24 false,.unit 22 72 false,.unit 212 3 true,.unit 18 56 false,.unit 2 19 false,.conflict 124]⟩,
⟨214,.derived ⟨1048576,282⟩ [.unit 14 52 false,.unit 2 19 false,.unit 7 24 false,.unit 18 56 false,.unit 22 72 false,.conflict 124]⟩,
⟨215,.derived ⟨4194368,1329227995784915872903807060280606720⟩ [.unit 78 1 true,.unit 1 2 false,.unit 152 20 false,.unit 212 3 true,.unit 210 4 true,.unit 2 19 false,.unit 14 52 false,.unit 214 8 false,.unit 86 40 true,.unit 61 39 false,.unit 85 7 true,.unit 6 23 false,.unit 17 55 false,.unit 21 71 false,.conflict 123]⟩,
⟨216,.derived ⟨2,1099511627780⟩ [.unit 157 8 true,.conflict 13]⟩,
⟨217,.derived ⟨4504802218213376,280⟩ [.unit 18 56 false,.unit 22 72 false,.conflict 128]⟩,
⟨218,.derived ⟨4503599627370498,1329227995784915872903807060280344604⟩ [.unit 8 35 false,.unit 216 40 false,.unit 156 36 false,.unit 217 8 false,.unit 80 24 true,.unit 49 23 false,.unit 79 7 true,.unit 12 39 false,.unit 17 55 false,.unit 21 71 false,.conflict 127]⟩,
⟨219,.derived ⟨274877907026,4194304⟩ [.unit 84 2 true,.unit 156 36 false,.unit 76 20 true,.unit 104 70 true,.conflict 41]⟩,
⟨220,.derived ⟨72,4456448⟩ [.unit 32 38 false,.unit 84 2 true,.unit 1 1 false,.unit 75 19 true,.unit 29 35 false,.unit 37 54 false,.conflict 100]⟩,
⟨221,.derived ⟨64,1329227995784915872903807060280606720⟩ [.unit 215 22 true,.unit 32 38 false,.unit 84 2 true,.unit 1 1 false,.unit 219 4 true,.unit 220 3 true,.unit 14 52 false,.conflict 218]⟩,
⟨222,.derived ⟨1168231104786,0⟩ [.unit 76 20 true,.unit 80 24 true,.unit 106 72 true,.conflict 43]⟩,
⟨223,.derived ⟨16,1329227995784915872903807060280606724⟩ [.unit 1 1 false,.unit 216 40 false,.unit 156 36 false,.unit 76 20 true,.unit 222 8 true,.unit 28 7 false,.unit 79 23 true,.unit 33 39 false,.unit 42 71 false,.conflict 105]⟩,
⟨224,.derived ⟨138,262144⟩ [.unit 75 19 true,.unit 29 35 false,.unit 79 23 true,.unit 33 39 false,.unit 38 55 false,.conflict 101]⟩
]
def entries14 : List (Entry 9) := [
⟨225,.derived ⟨8,1329227995784915872903807060280606724⟩ [.unit 1 1 false,.unit 216 40 false,.unit 75 19 true,.unit 29 35 false,.unit 224 7 true,.unit 28 8 false,.unit 80 24 true,.unit 102 56 true,.conflict 39]⟩,
⟨226,.derived ⟨0,1329227995784915872903807060280606724⟩ [.unit 1 1 false,.unit 223 4 true,.unit 225 3 true,.unit 14 52 false,.conflict 218]⟩,
⟨227,.derived ⟨276,262144⟩ [.unit 82 36 true,.unit 72 1 true,.unit 152 20 false,.unit 86 40 true,.unit 34 24 false,.unit 57 72 false,.conflict 98]⟩,
⟨228,.derived ⟨16,1329227995784915872903807060280606720⟩ [.unit 226 2 false,.unit 72 1 true,.unit 152 20 false,.unit 82 36 true,.unit 227 8 true,.unit 28 7 false,.unit 85 39 true,.unit 33 23 false,.unit 56 71 false,.conflict 97]⟩,
⟨229,.derived ⟨0,1329227995784915872903807060280606976⟩ [.unit 228 4 true,.unit 226 2 false,.unit 72 1 true,.unit 152 20 false,.unit 28 7 false,.unit 214 3 false,.unit 85 39 true,.unit 81 35 true,.unit 33 23 false,.unit 29 19 false,.unit 52 55 false,.conflict 93]⟩,
⟨230,.derived ⟨0,1329227995784915872903807060280606720⟩ [.unit 221 6 true,.unit 226 2 false,.unit 72 1 true,.unit 152 20 false,.unit 5 22 false,.unit 228 4 true,.unit 20 70 false,.unit 229 8 false,.unit 199 3 true,.unit 16 54 false,.unit 2 19 false,.unit 122 52 true,.conflict 14]⟩,
⟨231,.derived ⟨262144,192⟩ [.unit 74 2 true,.unit 11 38 false,.unit 73 1 true,.unit 5 22 false,.unit 26 103 false,.unit 6 23 false,.unit 12 39 false,.conflict 119]⟩,
⟨232,.derived ⟨1310848,36028797018963968⟩ [.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 89 36 true,.unit 50 35 false,.unit 88 19 true,.unit 160 4 false,.unit 64 71 false,.unit 38 23 false,.conflict 97]⟩,
⟨233,.derived ⟨1133871628544,0⟩ [.unit 73 1 true,.unit 74 2 true,.unit 171 3 false,.unit 151 52 true,.unit 102 56 true,.unit 155 72 true,.conflict 65]⟩,
⟨234,.derived ⟨549757124736,0⟩ [.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 89 36 true,.unit 50 35 false,.unit 171 3 false,.unit 232 55 false,.conflict 101]⟩,
⟨235,.derived ⟨1048832,1329227995784915872903807060280344576⟩ [.unit 230 18 false,.unit 73 1 true,.unit 74 2 true,.unit 171 3 false,.unit 160 4 false,.unit 151 52 true,.unit 213 104 false,.unit 89 36 true,.unit 50 35 false,.unit 233 40 true,.unit 61 39 false,.unit 57 72 false,.unit 234 7 true,.unit 231 6 false,.unit 203 70 false,.conflict 114]⟩,
⟨236,.derived ⟨72057594037928256,1329227995784915872903807060280344576⟩ [.unit 230 18 false,.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 235 20 true,.unit 35 19 false,.unit 88 35 true,.unit 171 3 false,.unit 160 4 false,.unit 213 104 false,.unit 208 38 true,.unit 109 54 true,.conflict 51]⟩,
⟨237,.derived ⟨72058143793742080,1329227995784915872903807060280344576⟩ [.unit 230 18 false,.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 235 20 true,.unit 35 19 false,.unit 88 35 true,.unit 50 36 false,.unit 171 3 false,.unit 160 4 false,.unit 94 24 true,.unit 49 23 false,.unit 236 6 true,.unit 231 7 false,.unit 105 71 true,.unit 93 55 true,.conflict 64]⟩,
⟨238,.derived ⟨262400,72057594038976512⟩ [.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 65 72 false,.conflict 149]⟩,
⟨239,.derived ⟨256,1329227995784915872903807060280344576⟩ [.unit 230 18 false,.unit 73 1 true,.unit 74 2 true,.unit 171 3 false,.unit 151 52 true,.unit 235 20 true,.unit 35 19 false,.unit 238 56 false,.unit 94 24 true,.unit 237 39 true,.unit 43 72 false,.unit 61 40 false,.conflict 155]⟩,
⟨240,.derived ⟨0,1329227995784915872903807060280344640⟩ [.unit 230 18 false,.unit 74 2 true,.unit 239 8 true,.unit 13 40 false,.unit 73 1 true,.unit 7 24 false,.unit 213 104 false,.unit 5 22 false,.unit 11 38 false,.conflict 120]⟩
]
def entries15 : List (Entry 9) := [
⟨241,.derived ⟨0,1329227995784915872903807644395896832⟩ [.unit 230 18 false,.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 160 4 false,.unit 171 3 false,.unit 240 6 false,.unit 208 38 true,.unit 59 103 false,.unit 239 8 true,.unit 28 7 false,.unit 52 55 false,.unit 51 54 false,.conflict 108]⟩,
⟨242,.derived ⟨0,1329227995784915872903807610036158464⟩ [.unit 230 18 false,.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 160 4 false,.unit 171 3 false,.unit 240 6 false,.unit 208 38 true,.unit 239 8 true,.unit 28 7 false,.unit 59 103 false,.unit 241 35 false,.unit 88 19 true,.unit 35 20 false,.unit 89 36 true,.unit 56 71 false,.unit 203 70 false,.conflict 113]⟩,
⟨243,.derived ⟨0,1329227995784915872903807060280344576⟩ [.unit 230 18 false,.unit 73 1 true,.unit 74 2 true,.unit 151 52 true,.unit 160 4 false,.unit 171 3 false,.unit 239 8 true,.unit 28 7 false,.unit 242 39 false,.unit 234 20 true,.unit 35 19 false,.unit 88 35 true,.unit 50 36 false,.unit 200 23 false,.unit 105 71 true,.unit 93 55 true,.conflict 64]⟩,
⟨244,.derived ⟨549756600448,0⟩ [.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 88 35 true,.unit 50 36 false,.unit 171 3 false,.unit 160 4 false,.unit 200 23 false,.unit 105 71 true,.unit 93 55 true,.conflict 64]⟩,
⟨245,.derived ⟨786496,16777216⟩ [.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 88 35 true,.unit 50 36 false,.unit 89 20 true,.unit 171 3 false,.unit 160 4 false,.unit 208 38 true,.unit 51 54 false,.unit 92 22 true,.unit 41 70 false,.unit 48 104 false,.unit 7 8 false,.unit 43 72 false,.conflict 114]⟩,
⟨246,.derived ⟨549756600384,0⟩ [.unit 243 120 false,.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 160 4 false,.unit 171 3 false,.unit 208 38 true,.unit 88 35 true,.unit 51 54 false,.unit 244 7 true,.unit 6 23 false,.unit 245 24 false,.unit 121 40 true,.unit 60 104 false,.unit 13 8 false,.unit 53 56 false,.conflict 109]⟩,
⟨247,.derived ⟨262208,1168231104512⟩ [.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 171 3 false,.unit 203 70 false,.unit 160 4 false,.unit 208 38 true,.unit 60 104 false,.unit 13 8 false,.unit 57 72 false,.conflict 114]⟩,
⟨248,.derived ⟨549756076096,0⟩ [.unit 243 120 false,.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 246 19 true,.unit 35 20 false,.unit 89 36 true,.unit 234 7 true,.unit 50 35 false,.unit 6 23 false,.unit 247 40 false,.unit 233 8 true,.unit 121 24 true,.conflict 7]⟩,
⟨249,.derived ⟨262208,68719476736⟩ [.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 160 4 false,.unit 171 3 false,.unit 208 38 true,.unit 248 39 true,.unit 59 103 false,.unit 12 7 false,.unit 56 71 false,.unit 203 70 false,.conflict 113]⟩,
⟨250,.derived ⟨262208,0⟩ [.unit 73 1 true,.unit 74 2 true,.unit 171 3 false,.unit 160 4 false,.unit 151 52 true,.unit 208 38 true,.unit 248 39 true,.unit 12 7 false,.unit 59 103 false,.unit 249 36 false,.unit 89 20 true,.unit 35 19 false,.unit 88 35 true,.unit 52 55 false,.unit 51 54 false,.conflict 108]⟩,
⟨251,.derived ⟨1099511889920,256⟩ [.unit 74 2 true,.unit 250 6 true,.unit 11 38 false,.unit 73 1 true,.unit 5 22 false,.unit 27 104 false,.unit 7 24 false,.conflict 120]⟩,
⟨252,.derived ⟨262400,1048576⟩ [.unit 243 120 false,.unit 250 6 true,.unit 231 7 false,.unit 74 2 true,.unit 73 1 true,.unit 151 52 true,.unit 35 19 false,.unit 244 39 true,.unit 88 35 true,.unit 52 55 false,.unit 171 3 false,.unit 110 56 true,.conflict 238]⟩,
⟨253,.derived ⟨262144,256⟩ [.unit 74 2 true,.unit 13 40 false,.conflict 251]⟩,
⟨254,.derived ⟨262144,0⟩ [.unit 243 120 false,.unit 73 1 true,.unit 74 2 true,.unit 151 52 true,.unit 160 4 false,.unit 171 3 false,.unit 250 6 true,.unit 231 7 false,.unit 253 8 false,.unit 252 20 false,.unit 89 36 true,.unit 234 39 true,.unit 232 55 false,.unit 56 71 false,.unit 110 56 true,.unit 115 72 true,.conflict 65]⟩,
⟨255,.derived ⟨4503599627370496,90⟩ [.unit 254 18 true,.unit 2 19 false,.unit 1 2 false,.unit 152 20 false,.unit 5 22 false,.unit 16 54 false,.unit 20 70 false,.conflict 122]⟩,
⟨256,.derived ⟨20282409603651670423947268063616,0⟩ [.unit 254 18 true,.unit 243 120 false,.unit 80 1 true,.unit 1 2 false,.unit 199 3 true,.unit 227 4 true,.unit 198 52 false,.unit 255 6 false,.unit 84 38 true,.unit 32 22 false,.unit 85 39 true,.unit 33 23 false,.unit 59 103 false,.conflict 130]⟩
]
def entries16 : List (Entry 9) := [
⟨257,.derived ⟨256,1099511627776⟩ [.unit 254 18 true,.unit 34 24 false,.unit 80 1 true,.unit 1 2 false,.unit 152 20 false,.unit 199 3 true,.unit 227 4 true,.unit 2 19 false,.unit 198 52 false,.unit 255 6 false,.unit 84 38 true,.unit 60 104 false,.unit 256 7 true,.unit 6 23 false,.unit 17 55 false,.unit 21 71 false,.conflict 123]⟩,
⟨258,.derived ⟨64,1099511627776⟩ [.unit 254 18 true,.unit 257 8 true,.unit 13 2 false,.unit 72 1 true,.unit 152 20 false,.unit 84 38 true,.unit 212 3 true,.unit 32 22 false,.unit 214 4 false,.conflict 210]⟩,
⟨259,.derived ⟨0,1099511627912⟩ [.unit 254 18 true,.unit 243 120 false,.unit 258 6 true,.unit 16 54 false,.unit 257 8 true,.unit 18 56 false,.unit 13 2 false,.unit 72 1 true,.unit 2 19 false,.unit 27 104 false,.unit 5 22 false,.unit 34 24 false,.unit 6 23 false,.unit 17 55 false,.unit 26 103 false,.conflict 135]⟩,
⟨260,.derived ⟨0,1099511627784⟩ [.unit 254 18 true,.unit 257 8 true,.unit 13 2 false,.unit 72 1 true,.unit 152 20 false,.unit 214 4 false,.unit 82 36 true,.unit 259 7 false,.unit 85 39 true,.unit 33 23 false,.unit 56 71 false,.conflict 97]⟩,
⟨261,.derived ⟨128,1099511627776⟩ [.unit 254 18 true,.unit 257 8 true,.unit 13 2 false,.unit 260 3 false,.unit 81 35 true,.unit 29 19 false,.unit 85 39 true,.unit 33 23 false,.unit 52 55 false,.conflict 93]⟩,
⟨262,.derived ⟨16,1099511627776⟩ [.unit 257 8 true,.unit 13 2 false,.unit 260 3 false,.unit 81 35 true,.unit 82 36 true,.unit 87 52 true,.conflict 50]⟩,
⟨263,.derived ⟨0,1099511627776⟩ [.unit 254 18 true,.unit 243 120 false,.unit 34 24 false,.unit 257 8 true,.unit 13 2 false,.unit 72 1 true,.unit 152 20 false,.unit 258 6 true,.unit 5 22 false,.unit 27 104 false,.unit 261 7 true,.unit 6 23 false,.unit 26 103 false,.unit 262 4 true,.unit 22 72 false,.unit 20 70 false,.unit 21 71 false,.conflict 137]⟩,
⟨264,.derived ⟨20282409608374036906816914325504,210⟩ [.unit 243 120 false,.unit 20 70 false,.unit 5 22 false,.unit 6 23 false,.unit 26 103 false,.unit 21 71 false,.conflict 137]⟩,
⟨265,.derived ⟨140,0⟩ [.unit 254 18 true,.unit 81 35 true,.unit 29 19 false,.unit 85 39 true,.unit 33 23 false,.unit 52 55 false,.conflict 93]⟩,
⟨266,.derived ⟨1048576,466⟩ [.unit 27 104 false,.unit 7 24 false,.unit 22 72 false,.conflict 264]⟩,
⟨267,.derived ⟨12,0⟩ [.unit 72 1 true,.unit 152 20 false,.unit 199 8 true,.unit 81 35 true,.unit 212 6 true,.unit 265 7 true,.unit 266 4 false,.unit 82 36 true,.unit 87 52 true,.conflict 50]⟩,
⟨268,.derived ⟨24,0⟩ [.unit 254 18 true,.unit 267 2 true,.unit 1 1 false,.unit 75 19 true,.unit 76 20 true,.unit 87 52 true,.conflict 35]⟩,
⟨269,.derived ⟨8,320⟩ [.unit 254 18 true,.unit 243 120 false,.unit 263 40 false,.unit 268 4 true,.unit 20 70 false,.unit 267 2 true,.unit 1 1 false,.unit 224 7 true,.unit 26 103 false,.unit 11 38 false,.unit 21 71 false,.unit 12 39 false,.unit 156 36 false,.unit 22 72 false,.unit 27 104 false,.conflict 141]⟩,
⟨270,.derived ⟨264,0⟩ [.unit 254 18 true,.unit 263 40 false,.unit 267 2 true,.unit 1 1 false,.unit 75 19 true,.unit 29 35 false,.unit 80 24 true,.unit 102 56 true,.conflict 39]⟩,
⟨271,.derived ⟨8,0⟩ [.unit 254 18 true,.unit 267 2 true,.unit 1 1 false,.unit 270 8 true,.unit 269 6 false,.unit 220 22 false,.conflict 78]⟩,
⟨272,.derived ⟨66,256⟩ [.unit 254 18 true,.unit 263 40 false,.unit 271 3 true,.unit 72 2 true,.unit 156 36 false,.unit 78 22 true,.unit 8 35 false,.unit 32 38 false,.unit 219 4 true,.unit 14 52 false,.conflict 217]⟩
]
def entries17 : List (Entry 9) := [
⟨273,.derived ⟨64,256⟩ [.unit 254 18 true,.unit 271 3 true,.unit 272 1 true,.unit 1 2 false,.unit 152 20 false,.unit 84 38 true,.unit 214 4 false,.unit 32 22 false,.conflict 210]⟩,
⟨274,.derived ⟨0,549755813892⟩ [.unit 254 18 true,.unit 1 1 false,.unit 12 7 false,.unit 33 23 false,.conflict 79]⟩,
⟨275,.derived ⟨192,0⟩ [.unit 254 18 true,.unit 243 120 false,.unit 263 40 false,.unit 273 8 false,.unit 86 2 true,.unit 274 39 false,.unit 1 1 false,.unit 78 22 true,.unit 80 24 true,.unit 48 104 false,.unit 32 38 false,.unit 79 23 true,.unit 132 103 true,.conflict 47]⟩,
⟨276,.derived ⟨64,0⟩ [.unit 254 18 true,.unit 263 40 false,.unit 271 3 true,.unit 273 8 false,.unit 86 2 true,.unit 1 1 false,.unit 8 35 false,.unit 156 36 false,.unit 222 4 true,.unit 14 52 false,.unit 274 39 false,.unit 275 7 true,.unit 17 55 false,.unit 21 71 false,.conflict 127]⟩,
⟨277,.derived ⟨0,18014398509481984⟩ [.unit 276 6 true,.unit 271 3 true,.conflict 16]⟩,
⟨278,.derived ⟨2,16⟩ [.unit 271 3 true,.unit 276 6 true,.unit 277 54 false,.unit 72 2 true,.unit 11 38 false,.unit 8 35 false,.unit 156 36 false,.unit 14 52 false,.unit 20 70 false,.conflict 126]⟩,
⟨279,.derived ⟨549755813890,128⟩ [.unit 271 3 true,.unit 276 6 true,.unit 243 120 false,.unit 277 54 false,.unit 263 40 false,.unit 72 2 true,.unit 156 36 false,.unit 278 4 false,.unit 222 8 true,.unit 27 104 false,.unit 18 56 false,.unit 11 38 false,.unit 8 35 false,.unit 17 55 false,.unit 26 103 false,.conflict 139]⟩,
⟨280,.derived ⟨549755813890,0⟩ [.unit 72 2 true,.unit 156 36 false,.unit 278 4 false,.unit 76 20 true,.unit 279 7 false,.unit 79 23 true,.unit 105 71 true,.conflict 42]⟩,
⟨281,.derived ⟨549755813888,0⟩ [.unit 254 18 true,.unit 263 40 false,.unit 271 3 true,.unit 276 6 true,.unit 243 120 false,.unit 277 54 false,.unit 280 1 true,.unit 1 2 false,.unit 2 19 false,.unit 5 22 false,.unit 86 8 true,.unit 85 7 true,.unit 18 56 false,.unit 27 104 false,.unit 7 24 false,.unit 6 23 false,.unit 17 55 false,.unit 26 103 false,.conflict 135]⟩,
⟨282,.derived ⟨0,8388608⟩ [.unit 281 39 true,.unit 254 18 true,.conflict 33]⟩,
⟨283,.derived ⟨0,4⟩ [.unit 281 39 true,.conflict 274]⟩,
⟨284,.derived ⟨2,0⟩ [.unit 283 2 false,.conflict 72]⟩,
⟨285,.derived ⟨0,1048576⟩ [.unit 283 2 false,.unit 284 1 true,.conflict 152]⟩,
⟨286,.derived ⟨256,0⟩ [.unit 283 2 false,.unit 263 40 false,.conflict 86]⟩,
⟨287,.derived ⟨0,524288⟩ [.unit 284 1 true,.unit 271 3 true,.conflict 2]⟩,
⟨288,.derived ⟨0,4194304⟩ [.unit 284 1 true,.unit 276 6 true,.conflict 5]⟩
]
def entries18 : List (Entry 9) := [
⟨289,.derived ⟨0,16⟩ [.unit 285 20 false,.unit 271 3 true,.unit 286 8 true,.unit 284 1 true,.conflict 214]⟩,
⟨290,.derived ⟨0,72057594037927936⟩ [.unit 286 8 true,.unit 271 3 true,.conflict 18]⟩,
⟨291,.derived ⟨0,20282409603651670423947251286016⟩ [.unit 286 8 true,.unit 276 6 true,.conflict 27]⟩,
⟨292,.derived ⟨0,16777216⟩ [.unit 286 8 true,.unit 284 1 true,.conflict 7]⟩,
⟨293,.derived ⟨68719476736,0⟩ [.unit 289 4 false,.unit 283 2 false,.conflict 82]⟩,
⟨294,.derived ⟨0,2361183241434822606848⟩ [.unit 293 36 true,.unit 281 39 true,.conflict 56]⟩,
⟨295,.derived ⟨128,0⟩ [.unit 294 71 false,.unit 282 23 false,.unit 285 20 false,.unit 289 4 false,.conflict 97]⟩,
⟨296,.derived ⟨0,36028797018963968⟩ [.unit 295 7 true,.unit 271 3 true,.conflict 17]⟩,
⟨297,.derived ⟨0,10141204801825835211973625643008⟩ [.unit 295 7 true,.unit 276 6 true,.conflict 26]⟩,
⟨298,.derived ⟨0,0⟩ [.unit 297 103 false,.unit 296 55 false,.unit 292 24 false,.unit 288 22 false,.unit 287 19 false,.unit 277 54 false,.unit 282 23 false,.unit 290 56 false,.unit 291 104 false,.unit 243 120 false,.conflict 135]⟩
]
def tree : Tree 9 := (.split 145 (.split 65 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.bucket entries3))) (.split 97 (.split 81 (.bucket entries4) (.bucket entries5)) (.split 113 (.bucket entries6) (.split 129 (.bucket entries7) (.bucket entries8))))) (.split 225 (.split 177 (.split 161 (.bucket entries9) (.bucket entries10)) (.split 193 (.bucket entries11) (.split 209 (.bucket entries12) (.bucket entries13)))) (.split 257 (.split 241 (.bucket entries14) (.bucket entries15)) (.split 273 (.bucket entries16) (.split 289 (.bucket entries17) (.bucket entries18))))))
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
theorem checked10 : entries10.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked11 : entries11.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked12 : entries12.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked13 : entries13.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked14 : entries14.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked15 : entries15.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked16 : entries16.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked17 : entries17.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked18 : entries18.all (tree.checkEntry gain 8) = true := by decide +kernel
end UniformD91AllH58Seed04
end Erdos23SwitchSat
