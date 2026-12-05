import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH57Seed09
def weights : List ℕ := [5,4,3,2,1,1,1,1,1]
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
⟨40,.initial (.triangle 1 4 6)⟩,
⟨41,.initial (.triangle 1 4 8)⟩,
⟨42,.initial (.triangle 1 5 6)⟩,
⟨43,.initial (.triangle 1 5 7)⟩,
⟨44,.initial (.triangle 1 5 8)⟩,
⟨45,.initial (.triangle 1 6 7)⟩,
⟨46,.initial (.triangle 1 6 8)⟩,
⟨47,.initial (.triangle 1 7 8)⟩,
⟨48,.initial (.triangle 2 3 5)⟩
]
def entries3 : List (Entry 9) := [
⟨49,.initial (.triangle 2 3 6)⟩,
⟨50,.initial (.triangle 2 3 7)⟩,
⟨51,.initial (.triangle 2 3 8)⟩,
⟨52,.initial (.triangle 2 4 5)⟩,
⟨53,.initial (.triangle 2 4 8)⟩,
⟨54,.initial (.triangle 2 5 6)⟩,
⟨55,.initial (.triangle 2 5 7)⟩,
⟨56,.initial (.triangle 2 5 8)⟩,
⟨57,.initial (.triangle 2 6 7)⟩,
⟨58,.initial (.triangle 2 6 8)⟩,
⟨59,.initial (.triangle 2 7 8)⟩,
⟨60,.initial (.triangle 3 6 8)⟩,
⟨61,.initial (.triangle 3 7 8)⟩,
⟨62,.initial (.triangle 4 5 8)⟩,
⟨63,.initial (.triangle 4 6 8)⟩,
⟨64,.initial (.triangle 4 7 8)⟩
]
def entries4 : List (Entry 9) := [
⟨65,.initial (.triangle 5 6 7)⟩,
⟨66,.initial (.triangle 5 6 8)⟩,
⟨67,.initial (.triangle 5 7 8)⟩,
⟨68,.initial (.triangle 6 7 8)⟩,
⟨69,.initial (.switch [0,1] [(0,1)])⟩,
⟨70,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨71,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨72,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨73,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨74,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨75,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨76,.initial (.switch [0,2,7] [(0,2),(0,7),(2,7)])⟩,
⟨77,.initial (.switch [0,2,8] [(0,2),(0,8),(2,8)])⟩,
⟨78,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨79,.initial (.switch [0,1,2,4] [(0,4),(1,2),(1,4),(2,4)])⟩,
⟨80,.initial (.switch [0,1,2,5] [(0,5),(1,2),(1,5),(2,5)])⟩
]
def entries5 : List (Entry 9) := [
⟨81,.initial (.switch [0,1,2,6] [(0,6),(1,2),(1,6),(2,6)])⟩,
⟨82,.initial (.switch [0,1,2,7] [(0,7),(1,2),(1,7),(2,7)])⟩,
⟨83,.initial (.switch [0,1,2,8] [(0,8),(1,2),(1,8),(2,8)])⟩,
⟨84,.initial (.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨85,.initial (.switch [0,1,4,6] [(0,4),(0,6),(1,4),(1,6),(4,6)])⟩,
⟨86,.initial (.switch [0,1,4,8] [(0,4),(0,8),(1,4),(1,8),(4,8)])⟩,
⟨87,.initial (.switch [0,1,5,6] [(0,5),(0,6),(1,5),(1,6),(5,6)])⟩,
⟨88,.initial (.switch [0,1,5,7] [(0,5),(0,7),(1,5),(1,7),(5,7)])⟩,
⟨89,.initial (.switch [0,1,5,8] [(0,5),(0,8),(1,5),(1,8),(5,8)])⟩,
⟨90,.initial (.switch [0,1,6,7] [(0,6),(0,7),(1,6),(1,7),(6,7)])⟩,
⟨91,.initial (.switch [0,1,6,8] [(0,6),(0,8),(1,6),(1,8),(6,8)])⟩,
⟨92,.initial (.switch [0,1,7,8] [(0,7),(0,8),(1,7),(1,8),(7,8)])⟩,
⟨93,.initial (.switch [0,2,3,5] [(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨94,.initial (.switch [0,2,3,7] [(0,3),(0,7),(2,3),(2,7),(3,7)])⟩,
⟨95,.initial (.switch [0,2,3,8] [(0,3),(0,8),(2,3),(2,8),(3,8)])⟩,
⟨96,.initial (.switch [0,3,4,6] [(0,3),(0,4),(0,6),(3,4),(3,6),(4,6)])⟩
]
def entries6 : List (Entry 9) := [
⟨97,.initial (.switch [0,3,4,8] [(0,3),(0,4),(0,8),(3,4),(3,8),(4,8)])⟩,
⟨98,.initial (.switch [0,3,5,6] [(0,3),(0,5),(0,6),(3,5),(3,6),(5,6)])⟩,
⟨99,.initial (.switch [0,3,5,7] [(0,3),(0,5),(0,7),(3,5),(3,7),(5,7)])⟩,
⟨100,.initial (.switch [0,3,5,8] [(0,3),(0,5),(0,8),(3,5),(3,8),(5,8)])⟩,
⟨101,.initial (.switch [0,3,6,7] [(0,3),(0,6),(0,7),(3,6),(3,7),(6,7)])⟩,
⟨102,.initial (.switch [0,3,6,8] [(0,3),(0,6),(0,8),(3,6),(3,8),(6,8)])⟩,
⟨103,.initial (.switch [0,3,7,8] [(0,3),(0,7),(0,8),(3,7),(3,8),(7,8)])⟩,
⟨104,.initial (.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨105,.initial (.switch [1,2,4,6] [(1,2),(1,4),(1,6),(2,4),(2,6),(4,6)])⟩,
⟨106,.initial (.switch [1,2,4,7] [(1,2),(1,4),(1,7),(2,4),(2,7),(4,7)])⟩,
⟨107,.initial (.switch [1,2,4,8] [(1,2),(1,4),(1,8),(2,4),(2,8),(4,8)])⟩,
⟨108,.initial (.switch [1,2,5,6] [(1,2),(1,5),(1,6),(2,5),(2,6),(5,6)])⟩,
⟨109,.initial (.switch [1,2,5,7] [(1,2),(1,5),(1,7),(2,5),(2,7),(5,7)])⟩,
⟨110,.initial (.switch [1,2,5,8] [(1,2),(1,5),(1,8),(2,5),(2,8),(5,8)])⟩,
⟨111,.initial (.switch [1,2,6,7] [(1,2),(1,6),(1,7),(2,6),(2,7),(6,7)])⟩,
⟨112,.initial (.switch [1,2,6,8] [(1,2),(1,6),(1,8),(2,6),(2,8),(6,8)])⟩
]
def entries7 : List (Entry 9) := [
⟨113,.initial (.switch [1,2,7,8] [(1,2),(1,7),(1,8),(2,7),(2,8),(7,8)])⟩,
⟨114,.initial (.switch [0,1,3,6,7] [(0,6),(0,7),(1,3),(1,6),(1,7),(3,6),(3,7),(6,7)])⟩,
⟨115,.initial (.switch [0,2,4,5,6] [(0,4),(0,5),(0,6),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨116,.initial (.switch [0,2,4,5,7] [(0,4),(0,5),(0,7),(2,4),(2,5),(2,7),(4,5),(4,7),(5,7)])⟩,
⟨117,.initial (.switch [0,2,4,6,7] [(0,4),(0,6),(0,7),(2,4),(2,6),(2,7),(4,6),(4,7),(6,7)])⟩,
⟨118,.initial (.switch [0,2,5,6,7] [(0,5),(0,6),(0,7),(2,5),(2,6),(2,7),(5,6),(5,7),(6,7)])⟩,
⟨119,.initial (.switch [0,4,5,6,7] [(0,4),(0,5),(0,6),(0,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨120,.initial (.switch [1,2,3,5,8] [(1,3),(1,5),(1,8),(2,3),(2,5),(2,8),(3,5),(3,8),(5,8)])⟩,
⟨121,.initial (.switch [1,3,4,5,6] [(1,3),(1,4),(1,5),(1,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨122,.initial (.switch [1,3,5,6,7] [(1,3),(1,5),(1,6),(1,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨123,.initial (.switch [1,3,5,6,8] [(1,3),(1,5),(1,6),(1,8),(3,5),(3,6),(3,8),(5,6),(5,8),(6,8)])⟩,
⟨124,.initial (.switch [1,3,5,7,8] [(1,3),(1,5),(1,7),(1,8),(3,5),(3,7),(3,8),(5,7),(5,8),(7,8)])⟩,
⟨125,.initial (.switch [1,3,6,7,8] [(1,3),(1,6),(1,7),(1,8),(3,6),(3,7),(3,8),(6,7),(6,8),(7,8)])⟩,
⟨126,.derived ⟨8,262144⟩ [.unit 69 1 true,.unit 1 2 false,.unit 71 19 true,.unit 72 35 true,.conflict 29]⟩,
⟨127,.derived ⟨4,20282719093383858251885621280784⟩ [.unit 69 1 true,.unit 70 18 true,.unit 126 3 true,.unit 2 19 false,.unit 63 70 false,.unit 62 69 false,.unit 66 86 false,.unit 3 20 false,.unit 22 8 false,.unit 14 52 false,.unit 77 40 true,.unit 56 37 false,.unit 58 38 false,.unit 74 5 true,.unit 75 6 true,.unit 4 21 false,.unit 15 53 false,.unit 5 22 false,.unit 16 54 false,.conflict 121]⟩,
⟨128,.derived ⟨4,1329248278504009256762058945901625344⟩ [.unit 64 71 false,.unit 63 70 false,.unit 62 69 false,.unit 67 87 false,.unit 66 86 false,.unit 68 103 false,.unit 127 4 false,.unit 73 36 true,.unit 53 40 false,.unit 77 8 true,.unit 25 5 false,.unit 27 6 false,.unit 28 7 false,.conflict 119]⟩
]
def entries8 : List (Entry 9) := [
⟨129,.derived ⟨16,1329248278504009256762058945901625600⟩ [.unit 64 71 false,.unit 63 70 false,.unit 62 69 false,.unit 67 87 false,.unit 66 86 false,.unit 68 103 false,.unit 25 5 false,.unit 27 6 false,.unit 28 7 false,.conflict 119]⟩,
⟨130,.derived ⟨48,309489732187827938386771968⟩ [.unit 62 69 false,.unit 41 20 false,.unit 44 21 false,.conflict 84]⟩,
⟨131,.derived ⟨48,1329248278504009256762058945901625344⟩ [.unit 69 1 true,.unit 129 8 false,.unit 128 2 true,.unit 1 18 false,.unit 64 71 false,.unit 63 70 false,.unit 62 69 false,.unit 67 87 false,.unit 66 86 false,.unit 68 103 false,.unit 130 24 false,.unit 83 40 true,.unit 53 36 false,.unit 56 37 false,.unit 58 38 false,.unit 115 6 true,.unit 59 39 false,.unit 116 7 true,.unit 5 22 false,.unit 6 23 false,.conflict 111]⟩,
⟨132,.derived ⟨16,1329248278504009256762060045413253120⟩ [.unit 69 1 true,.unit 128 2 true,.unit 131 5 true,.unit 10 37 false,.unit 4 21 false,.unit 1 18 false,.unit 64 71 false,.unit 63 70 false,.unit 67 87 false,.unit 66 86 false,.unit 68 103 false,.unit 53 36 false,.unit 58 38 false,.unit 59 39 false,.unit 108 22 true,.unit 109 23 true,.unit 5 6 false,.unit 6 7 false,.conflict 117]⟩,
⟨133,.derived ⟨16,1329248278504009256762058945901625344⟩ [.unit 69 1 true,.unit 128 2 true,.unit 1 18 false,.unit 63 70 false,.unit 66 86 false,.unit 129 8 false,.unit 131 5 true,.unit 4 21 false,.unit 10 37 false,.unit 132 40 false,.unit 83 24 true,.unit 41 20 false,.unit 46 22 false,.unit 108 38 true,.unit 85 6 true,.conflict 11]⟩,
⟨134,.derived ⟨2951479051862248783872,1329227996094400882725152129021902852⟩ [.unit 69 1 true,.unit 1 18 false,.unit 67 87 false,.unit 44 21 false,.unit 47 23 false,.unit 104 37 true,.unit 106 39 true,.unit 10 5 false,.unit 12 7 false,.conflict 88]⟩,
⟨135,.derived ⟨0,1329248278504009256762058945901625344⟩ [.unit 69 1 true,.unit 67 87 false,.unit 66 86 false,.unit 68 103 false,.unit 62 69 false,.unit 63 70 false,.unit 64 71 false,.unit 128 2 true,.unit 1 18 false,.unit 133 4 true,.unit 3 20 false,.unit 22 8 false,.unit 9 36 false,.unit 134 24 false,.unit 83 40 true,.unit 56 37 false,.unit 58 38 false,.unit 59 39 false,.unit 104 21 true,.unit 105 22 true,.unit 106 23 true,.unit 4 5 false,.unit 5 6 false,.unit 6 7 false,.conflict 118]⟩,
⟨136,.derived ⟨274878169088,80⟩ [.unit 69 1 true,.unit 70 2 true,.unit 9 36 false,.unit 3 20 false,.unit 5 22 false,.unit 20 70 false,.conflict 105]⟩,
⟨137,.derived ⟨549756076032,144⟩ [.unit 69 1 true,.unit 70 2 true,.unit 9 36 false,.unit 3 20 false,.unit 6 23 false,.unit 21 71 false,.conflict 106]⟩,
⟨138,.derived ⟨10141436915583201221737242165248,16⟩ [.unit 69 1 true,.unit 3 20 false,.unit 70 2 true,.unit 9 36 false,.unit 136 6 false,.unit 137 7 false,.unit 118 5 true,.unit 4 21 false,.unit 19 69 false,.conflict 104]⟩,
⟨139,.derived ⟨10141436915583201221737241903104,16⟩ [.unit 69 1 true,.unit 138 18 true,.unit 1 2 false,.unit 126 3 true,.unit 74 5 true,.unit 75 6 true,.unit 76 7 true,.unit 2 19 false,.unit 17 55 false,.unit 16 54 false,.unit 15 53 false,.unit 4 21 false,.unit 5 22 false,.unit 6 23 false,.conflict 122]⟩,
⟨140,.derived ⟨0,1329248278504004534395577175768039440⟩ [.unit 67 87 false,.unit 66 86 false,.unit 68 103 false,.unit 56 37 false,.unit 58 38 false,.unit 59 39 false,.conflict 139]⟩,
⟨141,.derived ⟨1236950581252,309485009821345068724781056⟩ [.unit 74 5 true,.unit 77 8 true,.conflict 25]⟩,
⟨142,.derived ⟨4722366484106595794944,309485009821345068724781072⟩ [.unit 69 1 true,.unit 3 20 false,.unit 141 2 true,.unit 1 18 false,.unit 9 36 false,.unit 107 24 true,.unit 44 21 false,.unit 104 69 true,.unit 80 5 true,.conflict 19]⟩,
⟨143,.derived ⟨4722366483969157103616,1329227996094400882725152129005125648⟩ [.unit 69 1 true,.unit 142 37 true,.unit 3 20 false,.unit 67 87 false,.unit 70 2 true,.unit 9 36 false,.unit 10 5 false,.unit 107 24 true,.unit 44 21 false,.unit 47 23 false,.unit 88 7 true,.unit 12 39 false,.conflict 137]⟩,
⟨144,.derived ⟨0,1329248278504004534395576076256411664⟩ [.unit 69 1 true,.unit 135 72 false,.unit 66 86 false,.unit 140 40 false,.unit 142 37 true,.unit 143 18 true,.unit 1 2 false,.unit 31 21 false,.unit 77 8 true,.unit 25 5 false,.unit 27 6 false,.unit 75 38 true,.unit 87 22 true,.conflict 32]⟩
]
def entries9 : List (Entry 9) := [
⟨145,.derived ⟨16,309485009821345206163996672⟩ [.unit 69 1 true,.unit 56 40 false,.unit 1 2 false,.unit 31 21 false,.unit 77 8 true,.unit 73 36 true,.unit 25 5 false,.unit 52 69 false,.unit 30 20 false,.conflict 84]⟩,
⟨146,.derived ⟨3407888,137438953472⟩ [.unit 70 2 true,.unit 10 5 false,.unit 79 36 true,.unit 84 69 true,.conflict 52]⟩,
⟨147,.derived ⟨786432,0⟩ [.unit 70 2 true,.unit 71 3 true,.unit 78 35 true,.conflict 8]⟩,
⟨148,.derived ⟨77371252455336267183292528,1572864⟩ [.unit 69 1 true,.unit 35 52 false,.unit 2 3 false,.unit 87 22 true,.unit 40 70 false,.unit 37 54 false,.conflict 96]⟩,
⟨149,.derived ⟨77375974821820236340396048,20282409603651670424084690239488⟩ [.unit 69 1 true,.unit 147 19 true,.unit 2 3 false,.unit 70 2 true,.unit 10 5 false,.unit 146 20 true,.unit 35 52 false,.unit 148 6 true,.unit 27 8 false,.unit 83 24 true,.unit 97 56 true,.conflict 39]⟩,
⟨150,.derived ⟨0,1329248278504004534395576213695365120⟩ [.unit 69 1 true,.unit 144 4 false,.unit 135 72 false,.unit 67 87 false,.unit 66 86 false,.unit 68 103 false,.unit 56 40 false,.unit 145 18 false,.unit 70 2 true,.unit 10 5 false,.unit 147 19 true,.unit 2 3 false,.unit 149 21 true,.unit 36 53 false,.unit 44 24 false,.unit 83 8 true,.unit 27 6 false,.unit 28 7 false,.unit 98 54 true,.unit 99 55 true,.unit 37 22 false,.unit 38 23 false,.conflict 90]⟩,
⟨151,.derived ⟨77371252464343466436198496,34359738368⟩ [.unit 69 1 true,.unit 147 19 true,.unit 2 3 false,.unit 98 54 true,.unit 37 22 false,.unit 49 38 false,.conflict 81]⟩,
⟨152,.derived ⟨4722366483007084429360,20282719088661491769015976067072⟩ [.unit 69 1 true,.unit 147 19 true,.unit 2 3 false,.unit 66 86 false,.unit 80 21 true,.unit 44 24 false,.unit 36 53 false,.unit 93 35 true,.unit 151 6 true,.unit 27 8 false,.unit 83 40 true,.unit 86 20 true,.unit 51 56 false,.unit 35 52 false,.conflict 97]⟩,
⟨153,.derived ⟨77371252455336404622508032,64⟩ [.unit 69 1 true,.unit 70 2 true,.unit 5 22 false,.unit 11 38 false,.conflict 108]⟩,
⟨154,.derived ⟨4456448,1329248278504004534395576076256411648⟩ [.unit 69 1 true,.unit 66 86 false,.unit 150 37 false,.unit 135 72 false,.unit 144 4 false,.unit 152 5 true,.unit 4 21 false,.unit 153 6 false,.unit 25 8 false,.unit 70 2 true,.unit 67 87 false,.unit 68 103 false,.unit 108 38 true,.unit 58 40 false,.unit 83 24 true,.unit 47 23 false,.unit 109 39 true,.unit 90 7 true,.conflict 12]⟩,
⟨155,.derived ⟨262144,1329248278504004534395576076256411648⟩ [.unit 69 1 true,.unit 150 37 false,.unit 144 4 false,.unit 135 72 false,.unit 66 86 false,.unit 147 19 true,.unit 2 3 false,.unit 152 5 true,.unit 4 21 false,.unit 25 8 false,.unit 153 6 false,.unit 154 22 true,.unit 46 24 false,.unit 37 54 false,.unit 86 20 true,.unit 35 52 false,.unit 40 70 false,.conflict 96]⟩,
⟨156,.derived ⟨0,1329248278504004534395576076256411648⟩ [.unit 69 1 true,.unit 135 72 false,.unit 144 4 false,.unit 150 37 false,.unit 155 18 true,.unit 1 2 false,.unit 74 5 true,.unit 141 40 true,.unit 73 36 true,.unit 25 8 false,.unit 34 24 false,.unit 30 20 false,.conflict 86]⟩,
⟨157,.derived ⟨4,1329248278194519524574232107043258408⟩ [.unit 69 1 true,.unit 15 53 false,.unit 4 21 false,.unit 2 19 false,.unit 68 103 false,.unit 58 38 false,.unit 59 39 false,.unit 75 6 true,.unit 76 7 true,.unit 5 22 false,.unit 23 86 false,.unit 16 54 false,.unit 6 23 false,.unit 24 87 false,.unit 17 55 false,.conflict 122]⟩,
⟨158,.derived ⟨137438953472,1329248278194519524574231007531892736⟩ [.unit 69 1 true,.unit 156 88 false,.unit 68 103 false,.unit 1 2 false,.unit 126 3 true,.unit 74 5 true,.unit 2 19 false,.unit 4 21 false,.unit 15 53 false,.unit 157 40 false,.unit 77 8 true,.unit 7 24 false,.unit 27 6 false,.unit 28 7 false,.unit 18 56 false,.unit 120 35 true,.unit 75 38 true,.unit 76 39 true,.unit 49 54 false,.unit 32 22 false,.unit 33 23 false,.unit 50 55 false,.conflict 114]⟩,
⟨159,.derived ⟨137438953472,1329248278194519524574231007531630848⟩ [.unit 69 1 true,.unit 158 18 false,.unit 147 19 true,.unit 2 3 false,.unit 70 2 true,.unit 156 88 false,.unit 68 103 false,.unit 7 24 false,.unit 27 6 false,.unit 28 7 false,.unit 13 40 false,.unit 110 21 true,.unit 4 5 false,.unit 36 53 false,.unit 93 35 true,.unit 151 86 true,.unit 42 22 false,.unit 81 38 true,.unit 90 23 true,.unit 49 54 false,.unit 38 55 false,.conflict 101]⟩,
⟨160,.derived ⟨309485009821345206163996960,0⟩ [.unit 69 1 true,.unit 147 19 true,.unit 2 3 false,.unit 80 21 true,.unit 36 53 false,.unit 100 56 true,.unit 93 35 true,.unit 39 24 false,.unit 51 40 false,.conflict 83]⟩
]
def entries10 : List (Entry 9) := [
⟨161,.derived ⟨137447604224,160⟩ [.unit 69 1 true,.unit 4 21 false,.unit 70 2 true,.unit 24 87 false,.unit 12 39 false,.conflict 109]⟩,
⟨162,.derived ⟨137439215616,96⟩ [.unit 69 1 true,.unit 4 21 false,.unit 23 86 false,.conflict 153]⟩,
⟨163,.derived ⟨137443147776,1329248278194519524574231007531630592⟩ [.unit 158 18 false,.unit 156 88 false,.unit 159 8 false,.unit 160 5 true,.unit 162 6 false,.unit 68 103 false,.unit 81 38 true,.unit 58 40 false,.unit 83 24 true,.unit 47 23 false,.unit 161 7 false,.conflict 90]⟩,
⟨164,.derived ⟨10141204801825853226921891201216,0⟩ [.unit 69 1 true,.unit 147 19 true,.unit 2 3 false,.unit 82 23 true,.unit 101 55 true,.conflict 38]⟩,
⟨165,.derived ⟨137438953472,1329248278194519524574231007531630592⟩ [.unit 69 1 true,.unit 156 88 false,.unit 68 103 false,.unit 158 18 false,.unit 147 19 true,.unit 159 8 false,.unit 160 5 true,.unit 162 6 false,.unit 163 22 true,.unit 46 24 false,.unit 37 54 false,.unit 83 40 true,.unit 59 39 false,.unit 164 7 true,.unit 6 23 false,.conflict 161]⟩,
⟨166,.derived ⟨96,6815744⟩ [.unit 69 1 true,.unit 37 54 false,.unit 2 3 false,.unit 36 53 false,.unit 42 86 false,.conflict 98]⟩,
⟨167,.derived ⟨262208,1329248278194519524574231007535824896⟩ [.unit 69 1 true,.unit 147 19 true,.unit 2 3 false,.unit 165 37 true,.unit 70 2 true,.unit 10 5 false,.unit 156 88 false,.unit 68 103 false,.unit 46 24 false,.unit 37 54 false,.unit 166 21 false,.unit 89 8 true,.unit 28 7 false,.unit 101 55 true,.unit 164 39 true,.unit 38 23 false,.unit 55 87 false,.conflict 88]⟩,
⟨168,.derived ⟨262208,1329248278194519524574231007531630592⟩ [.unit 69 1 true,.unit 147 19 true,.unit 2 3 false,.unit 165 37 true,.unit 70 2 true,.unit 10 5 false,.unit 68 103 false,.unit 167 22 false,.unit 81 38 true,.unit 54 86 false,.unit 58 40 false,.unit 87 21 true,.unit 36 53 false,.unit 98 54 true,.unit 151 35 false,.unit 60 56 false,.unit 95 8 true,.unit 28 7 false,.unit 90 23 true,.unit 43 87 false,.unit 38 55 false,.conflict 99]⟩,
⟨169,.derived ⟨72057594038190080,1329248278194519524574231007531630592⟩ [.unit 69 1 true,.unit 70 2 true,.unit 168 6 true,.unit 11 38 false,.unit 27 8 false,.unit 5 22 false,.unit 147 19 true,.unit 2 3 false,.unit 165 37 true,.unit 10 5 false,.unit 156 88 false,.unit 68 103 false,.unit 100 53 true,.unit 48 35 false,.unit 36 21 false,.unit 95 40 true,.unit 89 24 true,.unit 59 39 false,.unit 47 23 false,.conflict 111]⟩,
⟨170,.derived ⟨262144,1329248278194519524574231007531630592⟩ [.unit 69 1 true,.unit 68 103 false,.unit 70 2 true,.unit 147 19 true,.unit 2 3 false,.unit 168 6 true,.unit 5 22 false,.unit 27 8 false,.unit 11 38 false,.unit 169 56 true,.unit 61 55 false,.unit 39 24 false,.unit 83 40 true,.unit 59 39 false,.unit 51 35 false,.unit 111 23 true,.unit 94 7 true,.conflict 6]⟩,
⟨171,.derived ⟨256,1329248278194519524574231007531630592⟩ [.unit 69 1 true,.unit 165 37 true,.unit 170 18 true,.unit 31 21 false,.unit 126 3 true,.unit 1 2 false,.unit 156 88 false,.unit 77 40 true,.unit 34 24 false,.unit 157 5 false,.conflict 89]⟩,
⟨172,.derived ⟨0,1329248278194519524574231007531630592⟩ [.unit 69 1 true,.unit 68 103 false,.unit 170 18 true,.unit 1 2 false,.unit 171 8 true,.unit 27 6 false,.unit 28 7 false,.unit 75 38 true,.unit 76 39 true,.unit 33 23 false,.unit 32 22 false,.conflict 90]⟩,
⟨173,.derived ⟨20282409603651670423947255480320,360⟩ [.unit 69 1 true,.unit 16 54 false,.unit 18 56 false,.unit 7 24 false,.unit 2 19 false,.unit 4 21 false,.unit 25 88 false,.unit 15 53 false,.unit 23 86 false,.conflict 123]⟩,
⟨174,.derived ⟨160,262144⟩ [.unit 69 1 true,.unit 1 2 false,.unit 76 39 true,.unit 33 23 false,.unit 74 37 true,.unit 31 21 false,.unit 55 87 false,.conflict 88]⟩,
⟨175,.derived ⟨20282409603651670423947255480448,262400⟩ [.unit 69 1 true,.unit 174 5 true,.unit 1 2 false,.unit 76 39 true,.unit 33 23 false,.unit 126 3 true,.unit 173 6 false,.unit 75 38 true,.unit 90 103 true,.conflict 57]⟩,
⟨176,.derived ⟨0,4456448⟩ [.unit 69 1 true,.unit 1 2 false,.unit 32 38 false,.unit 5 6 false,.conflict 75]⟩
]
def entries11 : List (Entry 9) := [
⟨177,.derived ⟨0,1329227995784915872903807060280606976⟩ [.unit 176 22 false,.unit 172 104 false,.unit 28 7 false,.conflict 175]⟩,
⟨178,.derived ⟨4194304,232⟩ [.unit 69 1 true,.unit 16 54 false,.unit 26 103 false,.unit 17 55 false,.unit 6 23 false,.unit 2 19 false,.unit 4 21 false,.unit 15 53 false,.unit 24 87 false,.unit 23 86 false,.conflict 122]⟩,
⟨179,.derived ⟨0,1329227995784915872903807060280606720⟩ [.unit 69 1 true,.unit 172 104 false,.unit 1 2 false,.unit 126 3 true,.unit 176 22 false,.unit 177 8 false,.unit 77 40 true,.unit 59 39 false,.unit 34 24 false,.unit 76 7 true,.unit 91 6 true,.unit 178 5 false,.unit 74 37 true,.unit 56 88 false,.unit 31 21 false,.conflict 89]⟩,
⟨180,.derived ⟨4456448,192⟩ [.unit 69 1 true,.unit 70 2 true,.unit 12 39 false,.unit 6 23 false,.unit 26 103 false,.unit 11 38 false,.conflict 111]⟩,
⟨181,.derived ⟨6553696,0⟩ [.unit 81 38 true,.unit 80 37 true,.unit 87 86 true,.conflict 54]⟩,
⟨182,.derived ⟨4456800,16777216⟩ [.unit 69 1 true,.unit 147 19 true,.unit 39 56 false,.unit 2 3 false,.unit 181 21 true,.unit 44 88 false,.unit 36 53 false,.conflict 100]⟩,
⟨183,.derived ⟨4194560,1329227995784915872903807060280344704⟩ [.unit 69 1 true,.unit 179 18 false,.unit 70 2 true,.unit 172 104 false,.unit 6 23 false,.unit 180 6 false,.unit 91 24 true,.unit 182 5 true,.unit 10 37 false,.conflict 161]⟩,
⟨184,.derived ⟨4194624,1329227995784915872903807060280344576⟩ [.unit 183 7 false,.unit 179 18 false,.unit 172 104 false,.unit 81 38 true,.unit 91 24 true,.unit 47 23 false,.unit 82 39 true,.unit 90 103 true,.conflict 57]⟩,
⟨185,.derived ⟨262144,96⟩ [.unit 70 2 true,.unit 10 37 false,.conflict 162]⟩,
⟨186,.derived ⟨137439215904,16777216⟩ [.unit 160 88 true,.unit 80 21 true,.conflict 44]⟩,
⟨187,.derived ⟨4194560,1329227995784915872903807060297121792⟩ [.unit 69 1 true,.unit 179 18 false,.unit 184 6 true,.unit 185 5 false,.unit 183 7 false,.unit 147 19 true,.unit 2 3 false,.unit 47 23 false,.unit 39 56 false,.unit 82 39 true,.unit 59 40 false,.unit 95 35 true,.unit 50 55 false,.unit 186 37 true,.unit 55 87 false,.unit 48 53 false,.conflict 99]⟩,
⟨188,.derived ⟨296,1271310319616⟩ [.unit 51 56 false,.unit 56 88 false,.unit 48 53 false,.conflict 100]⟩,
⟨189,.derived ⟨4194560,1329227995784915872903807060280344576⟩ [.unit 69 1 true,.unit 179 18 false,.unit 147 19 true,.unit 2 3 false,.unit 183 7 false,.unit 184 6 true,.unit 185 5 false,.unit 187 24 false,.unit 83 40 true,.unit 59 39 false,.unit 82 23 true,.unit 38 55 false,.unit 94 35 true,.unit 188 37 false,.unit 160 88 true,.unit 80 21 true,.unit 67 87 false,.unit 36 53 false,.conflict 99]⟩,
⟨190,.derived ⟨17039648,4194304⟩ [.unit 69 1 true,.unit 83 40 true,.unit 5 6 false,.unit 147 19 true,.unit 166 21 false,.unit 80 37 true,.unit 89 88 true,.conflict 56]⟩,
⟨191,.derived ⟨256,1329227995784915872903807060280344576⟩ [.unit 69 1 true,.unit 179 18 false,.unit 147 19 true,.unit 2 3 false,.unit 70 2 true,.unit 172 104 false,.unit 189 22 true,.unit 5 6 false,.unit 37 54 false,.unit 102 56 true,.unit 61 55 false,.unit 39 24 false,.unit 83 40 true,.unit 59 39 false,.unit 51 35 false,.unit 94 7 true,.unit 6 23 false,.unit 190 5 true,.unit 10 37 false,.conflict 161]⟩,
⟨192,.derived ⟨0,1329227995784915872903807060280344608⟩ [.unit 69 1 true,.unit 179 18 false,.unit 70 2 true,.unit 191 8 true,.unit 13 40 false,.unit 7 24 false,.unit 4 21 false,.unit 25 88 false,.unit 10 37 false,.conflict 110]⟩
]
def entries12 : List (Entry 9) := [
⟨193,.derived ⟨0,1329227995784915872939835891659046912⟩ [.unit 191 8 true,.unit 28 7 false,.unit 179 18 false,.unit 147 19 true,.unit 38 23 false,.unit 50 39 false,.conflict 82]⟩,
⟨194,.derived ⟨137438953536,1329227995784915872903807060280344576⟩ [.unit 69 1 true,.unit 192 5 false,.unit 179 18 false,.unit 80 21 true,.unit 147 19 true,.unit 36 53 false,.unit 191 8 true,.unit 28 7 false,.unit 2 3 false,.unit 93 35 true,.unit 193 55 false,.unit 99 87 true,.unit 43 23 false,.unit 166 22 false,.unit 151 86 true,.unit 90 103 true,.conflict 65]⟩,
⟨195,.derived ⟨0,1329227995784915872903807060280344640⟩ [.unit 69 1 true,.unit 179 18 false,.unit 70 2 true,.unit 191 8 true,.unit 13 40 false,.unit 7 24 false,.unit 172 104 false,.unit 5 22 false,.unit 11 38 false,.conflict 112]⟩,
⟨196,.derived ⟨12582912,1329227995784915872903807060280344576⟩ [.unit 69 1 true,.unit 172 104 false,.unit 191 8 true,.unit 7 24 false,.unit 179 18 false,.unit 70 2 true,.unit 13 40 false,.unit 112 38 true,.unit 195 6 false,.unit 28 7 false,.unit 82 39 true,.unit 90 103 true,.conflict 57]⟩,
⟨197,.derived ⟨4194304,1329227995784915872903807060280344576⟩ [.unit 69 1 true,.unit 195 6 false,.unit 192 5 false,.unit 191 8 true,.unit 28 7 false,.unit 179 18 false,.unit 147 19 true,.unit 2 3 false,.unit 181 21 true,.unit 36 53 false,.unit 196 23 true,.unit 38 55 false,.unit 43 87 false,.conflict 99]⟩,
⟨198,.derived ⟨0,1329227995784915872903807060288733184⟩ [.unit 69 1 true,.unit 179 18 false,.unit 147 19 true,.unit 197 22 true,.unit 37 54 false,.unit 195 6 false,.unit 191 8 true,.unit 28 7 false,.unit 2 3 false,.unit 45 103 false,.unit 38 55 false,.conflict 101]⟩,
⟨199,.derived ⟨0,1329227995784915872903807060280344576⟩ [.unit 179 18 false,.unit 147 19 true,.unit 191 8 true,.unit 28 7 false,.unit 192 5 false,.unit 195 6 false,.unit 194 37 true,.unit 197 22 true,.unit 166 21 false,.unit 198 23 false,.unit 82 39 true,.unit 88 87 true,.conflict 55]⟩,
⟨200,.derived ⟨8388832,4194304⟩ [.unit 176 18 false,.unit 82 39 true,.unit 147 19 true,.unit 166 21 false,.unit 80 37 true,.unit 88 87 true,.conflict 55]⟩,
⟨201,.derived ⟨25428096,32⟩ [.unit 69 1 true,.unit 199 120 false,.unit 70 2 true,.unit 10 37 false,.unit 4 21 false,.unit 92 8 true,.unit 13 40 false,.unit 25 88 false,.conflict 110]⟩,
⟨202,.derived ⟨64,20971520⟩ [.unit 69 1 true,.unit 176 18 false,.unit 147 19 true,.unit 37 54 false,.unit 2 3 false,.unit 46 104 false,.unit 7 8 false,.unit 39 56 false,.conflict 102]⟩,
⟨203,.derived ⟨8388800,4194304⟩ [.unit 202 24 false,.unit 176 18 false,.unit 200 5 true,.conflict 201]⟩,
⟨204,.derived ⟨192,4194304⟩ [.unit 69 1 true,.unit 176 18 false,.unit 147 19 true,.unit 37 54 false,.unit 2 3 false,.unit 203 23 true,.unit 45 103 false,.unit 38 55 false,.conflict 101]⟩,
⟨205,.derived ⟨64,4194304⟩ [.unit 69 1 true,.unit 199 120 false,.unit 176 18 false,.unit 70 2 true,.unit 202 24 false,.unit 204 7 true,.unit 6 23 false,.unit 12 39 false,.unit 113 40 true,.unit 13 8 false,.unit 190 5 true,.unit 10 37 false,.conflict 161]⟩,
⟨206,.derived ⟨262144,160⟩ [.unit 69 1 true,.unit 70 2 true,.unit 6 23 false,.unit 10 37 false,.conflict 161]⟩,
⟨207,.derived ⟨549781241920,0⟩ [.unit 199 120 false,.unit 205 22 false,.unit 81 38 true,.unit 70 2 true,.unit 113 40 true,.unit 13 8 false,.unit 58 104 false,.conflict 91]⟩,
⟨208,.derived ⟨262208,128⟩ [.unit 69 1 true,.unit 6 23 false,.unit 205 22 false,.unit 70 2 true,.unit 12 39 false,.unit 206 5 false,.unit 207 24 true,.unit 7 8 false,.conflict 182]⟩
]
def entries13 : List (Entry 9) := [
⟨209,.derived ⟨0,17039360⟩ [.unit 69 1 true,.unit 1 2 false,.unit 34 40 false,.unit 7 8 false,.conflict 77]⟩,
⟨210,.derived ⟨320,262144⟩ [.unit 69 1 true,.unit 209 24 false,.unit 1 2 false,.unit 75 38 true,.unit 205 22 false,.unit 77 40 true,.unit 91 104 true,.conflict 58]⟩,
⟨211,.derived ⟨96,262144⟩ [.unit 69 1 true,.unit 1 2 false,.unit 75 38 true,.unit 205 22 false,.unit 74 37 true,.unit 31 21 false,.unit 54 86 false,.conflict 87]⟩,
⟨212,.derived ⟨64,128⟩ [.unit 69 1 true,.unit 199 120 false,.unit 6 23 false,.unit 208 18 true,.unit 126 3 true,.unit 2 19 false,.unit 17 55 false,.unit 209 24 false,.unit 210 8 true,.unit 18 56 false,.unit 211 5 true,.unit 4 21 false,.unit 15 53 false,.unit 24 87 false,.unit 25 88 false,.conflict 124]⟩,
⟨213,.derived ⟨64,262144⟩ [.unit 69 1 true,.unit 212 7 false,.unit 205 22 false,.unit 1 2 false,.unit 75 38 true,.unit 76 39 true,.unit 33 23 false,.unit 57 103 false,.conflict 90]⟩,
⟨214,.derived ⟨8388672,0⟩ [.unit 205 22 false,.unit 213 18 false,.unit 81 38 true,.unit 212 7 false,.unit 82 39 true,.unit 90 103 true,.conflict 57]⟩,
⟨215,.derived ⟨17039360,288⟩ [.unit 69 1 true,.unit 70 2 true,.unit 10 37 false,.unit 4 21 false,.unit 13 40 false,.unit 25 88 false,.conflict 110]⟩,
⟨216,.derived ⟨16777280,32⟩ [.unit 205 22 false,.unit 213 18 false,.unit 81 38 true,.unit 215 8 false,.unit 91 104 true,.unit 83 40 true,.conflict 58]⟩,
⟨217,.derived ⟨64,16777216⟩ [.unit 69 1 true,.unit 199 120 false,.unit 213 18 false,.unit 147 19 true,.unit 214 23 true,.unit 38 55 false,.unit 2 3 false,.unit 212 7 false,.unit 7 8 false,.unit 39 56 false,.conflict 103]⟩,
⟨218,.derived ⟨64,0⟩ [.unit 69 1 true,.unit 205 22 false,.unit 212 7 false,.unit 213 18 false,.unit 147 19 true,.unit 2 3 false,.unit 214 23 true,.unit 38 55 false,.unit 217 24 false,.unit 216 5 false,.unit 181 21 true,.unit 36 53 false,.unit 43 87 false,.conflict 99]⟩,
⟨219,.derived ⟨0,4194304⟩ [.unit 218 6 true,.unit 69 1 true,.conflict 5]⟩,
⟨220,.derived ⟨160,10485760⟩ [.unit 69 1 true,.unit 174 18 false,.unit 147 19 true,.unit 2 3 false,.unit 38 55 false,.unit 36 53 false,.unit 43 87 false,.conflict 99]⟩,
⟨221,.derived ⟨16777632,0⟩ [.unit 199 120 false,.unit 174 18 false,.unit 92 23 true,.unit 83 40 true,.unit 220 21 false,.unit 80 37 true,.unit 89 88 true,.conflict 56]⟩,
⟨222,.derived ⟨16777504,0⟩ [.unit 69 1 true,.unit 219 22 false,.unit 218 6 true,.unit 221 7 true,.unit 180 18 true,.unit 1 2 false,.unit 74 37 true,.unit 77 40 true,.unit 31 21 false,.unit 56 88 false,.conflict 89]⟩,
⟨223,.derived ⟨16777216,384⟩ [.unit 69 1 true,.unit 218 6 true,.unit 199 120 false,.unit 219 22 false,.unit 27 104 false,.unit 6 23 false,.unit 180 18 true,.unit 26 103 false,.unit 126 3 true,.unit 2 19 false,.unit 17 55 false,.unit 16 54 false,.unit 18 56 false,.conflict 125]⟩,
⟨224,.derived ⟨16777248,0⟩ [.unit 219 22 false,.unit 218 6 true,.unit 222 8 true,.unit 27 104 false,.unit 223 7 false,.unit 174 18 false,.unit 70 2 true,.unit 11 38 false,.unit 13 40 false,.conflict 112]⟩
]
def entries14 : List (Entry 9) := [
⟨225,.derived ⟨262432,16777216⟩ [.unit 199 120 false,.unit 69 1 true,.unit 219 22 false,.unit 218 6 true,.unit 186 37 true,.unit 147 19 true,.unit 180 7 false,.unit 2 3 false,.unit 39 56 false,.unit 103 55 true,.unit 38 23 false,.unit 82 39 true,.unit 55 87 false,.unit 88 21 true,.unit 36 53 false,.unit 44 88 false,.conflict 100]⟩,
⟨226,.derived ⟨32,0⟩ [.unit 69 1 true,.unit 224 24 true,.unit 7 8 false,.unit 209 18 false,.conflict 225]⟩,
⟨227,.derived ⟨262144,0⟩ [.unit 226 5 true,.unit 218 6 true,.conflict 185]⟩,
⟨228,.derived ⟨0,4⟩ [.unit 227 18 true,.unit 69 1 true,.conflict 1]⟩,
⟨229,.derived ⟨8,0⟩ [.unit 227 18 true,.conflict 126]⟩,
⟨230,.derived ⟨0,16777216⟩ [.unit 227 18 true,.conflict 209]⟩,
⟨231,.derived ⟨0,128⟩ [.unit 229 3 true,.unit 226 5 true,.unit 219 22 false,.unit 218 6 true,.conflict 178]⟩,
⟨232,.derived ⟨549755813888,0⟩ [.unit 231 7 false,.unit 228 2 false,.conflict 76]⟩,
⟨233,.derived ⟨0,8388608⟩ [.unit 232 39 true,.unit 227 18 true,.conflict 33]⟩,
⟨234,.derived ⟨256,0⟩ [.unit 233 23 false,.unit 231 7 false,.unit 230 24 false,.unit 199 120 false,.conflict 92]⟩,
⟨235,.derived ⟨0,20282409603651670423947251286016⟩ [.unit 234 8 true,.unit 218 6 true,.conflict 27]⟩,
⟨236,.derived ⟨0,0⟩ [.unit 235 104 false,.unit 234 8 true,.unit 219 22 false,.unit 229 3 true,.unit 218 6 true,.unit 226 5 true,.conflict 173]⟩
]
def tree : Tree 9 := (.split 113 (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 81 (.split 65 (.bucket entries3) (.bucket entries4)) (.split 97 (.bucket entries5) (.bucket entries6)))) (.split 177 (.split 145 (.split 129 (.bucket entries7) (.bucket entries8)) (.split 161 (.bucket entries9) (.bucket entries10))) (.split 209 (.split 193 (.bucket entries11) (.bucket entries12)) (.split 225 (.bucket entries13) (.bucket entries14)))))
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
end UniformD91AllH57Seed09
end Erdos23SwitchSat
