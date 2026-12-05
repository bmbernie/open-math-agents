import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH57Seed18
def weights : List ℕ := [6,4,1,1,1,1,1,1,1]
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
⟨50,.initial (.triangle 3 4 8)⟩,
⟨51,.initial (.triangle 3 5 8)⟩,
⟨52,.initial (.triangle 3 6 8)⟩,
⟨53,.initial (.triangle 3 7 8)⟩,
⟨54,.initial (.triangle 4 5 8)⟩,
⟨55,.initial (.triangle 4 6 8)⟩,
⟨56,.initial (.triangle 4 7 8)⟩,
⟨57,.initial (.triangle 5 6 8)⟩,
⟨58,.initial (.triangle 5 7 8)⟩,
⟨59,.initial (.triangle 6 7 8)⟩,
⟨60,.initial (.switch [0,1] [(0,1)])⟩,
⟨61,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨62,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨63,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩,
⟨64,.initial (.switch [0,1,5] [(0,5),(1,5)])⟩
]
def entries4 : List (Entry 9) := [
⟨65,.initial (.switch [0,1,6] [(0,6),(1,6)])⟩,
⟨66,.initial (.switch [0,1,7] [(0,7),(1,7)])⟩,
⟨67,.initial (.switch [0,1,8] [(0,8),(1,8)])⟩,
⟨68,.initial (.switch [0,2,3,4] [(0,2),(0,3),(0,4),(2,3),(2,4),(3,4)])⟩,
⟨69,.initial (.switch [0,2,3,5] [(0,2),(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨70,.initial (.switch [0,2,3,6] [(0,2),(0,3),(0,6),(2,3),(2,6),(3,6)])⟩,
⟨71,.initial (.switch [0,2,3,7] [(0,2),(0,3),(0,7),(2,3),(2,7),(3,7)])⟩,
⟨72,.initial (.switch [0,2,3,8] [(0,2),(0,3),(0,8),(2,3),(2,8),(3,8)])⟩,
⟨73,.initial (.switch [0,2,4,5] [(0,2),(0,4),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨74,.initial (.switch [0,2,4,6] [(0,2),(0,4),(0,6),(2,4),(2,6),(4,6)])⟩,
⟨75,.initial (.switch [0,2,4,7] [(0,2),(0,4),(0,7),(2,4),(2,7),(4,7)])⟩,
⟨76,.initial (.switch [0,2,4,8] [(0,2),(0,4),(0,8),(2,4),(2,8),(4,8)])⟩,
⟨77,.initial (.switch [0,2,5,6] [(0,2),(0,5),(0,6),(2,5),(2,6),(5,6)])⟩,
⟨78,.initial (.switch [0,2,5,7] [(0,2),(0,5),(0,7),(2,5),(2,7),(5,7)])⟩,
⟨79,.initial (.switch [0,2,5,8] [(0,2),(0,5),(0,8),(2,5),(2,8),(5,8)])⟩,
⟨80,.initial (.switch [0,2,6,7] [(0,2),(0,6),(0,7),(2,6),(2,7),(6,7)])⟩
]
def entries5 : List (Entry 9) := [
⟨81,.initial (.switch [0,2,6,8] [(0,2),(0,6),(0,8),(2,6),(2,8),(6,8)])⟩,
⟨82,.initial (.switch [0,2,7,8] [(0,2),(0,7),(0,8),(2,7),(2,8),(7,8)])⟩,
⟨83,.initial (.switch [0,3,4,5] [(0,3),(0,4),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨84,.initial (.switch [0,3,4,6] [(0,3),(0,4),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨85,.initial (.switch [0,3,4,7] [(0,3),(0,4),(0,7),(3,4),(3,7),(4,7)])⟩,
⟨86,.initial (.switch [0,3,4,8] [(0,3),(0,4),(0,8),(3,4),(3,8),(4,8)])⟩,
⟨87,.initial (.switch [0,3,5,6] [(0,3),(0,5),(0,6),(3,5),(3,6),(5,6)])⟩,
⟨88,.initial (.switch [0,3,5,7] [(0,3),(0,5),(0,7),(3,5),(3,7),(5,7)])⟩,
⟨89,.initial (.switch [0,3,5,8] [(0,3),(0,5),(0,8),(3,5),(3,8),(5,8)])⟩,
⟨90,.initial (.switch [0,3,6,7] [(0,3),(0,6),(0,7),(3,6),(3,7),(6,7)])⟩,
⟨91,.initial (.switch [0,3,6,8] [(0,3),(0,6),(0,8),(3,6),(3,8),(6,8)])⟩,
⟨92,.initial (.switch [0,3,7,8] [(0,3),(0,7),(0,8),(3,7),(3,8),(7,8)])⟩,
⟨93,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨94,.initial (.switch [0,4,5,7] [(0,4),(0,5),(0,7),(4,5),(4,7),(5,7)])⟩,
⟨95,.initial (.switch [0,4,5,8] [(0,4),(0,5),(0,8),(4,5),(4,8),(5,8)])⟩,
⟨96,.initial (.switch [0,4,6,7] [(0,4),(0,6),(0,7),(4,6),(4,7),(6,7)])⟩
]
def entries6 : List (Entry 9) := [
⟨97,.initial (.switch [0,4,6,8] [(0,4),(0,6),(0,8),(4,6),(4,8),(6,8)])⟩,
⟨98,.initial (.switch [0,4,7,8] [(0,4),(0,7),(0,8),(4,7),(4,8),(7,8)])⟩,
⟨99,.initial (.switch [0,5,6,7] [(0,5),(0,6),(0,7),(5,6),(5,7),(6,7)])⟩,
⟨100,.initial (.switch [0,5,6,8] [(0,5),(0,6),(0,8),(5,6),(5,8),(6,8)])⟩,
⟨101,.initial (.switch [0,5,7,8] [(0,5),(0,7),(0,8),(5,7),(5,8),(7,8)])⟩,
⟨102,.initial (.switch [0,6,7,8] [(0,6),(0,7),(0,8),(6,7),(6,8),(7,8)])⟩,
⟨103,.initial (.switch [1,2,3,4,5,6] [(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨104,.initial (.switch [1,2,3,4,5,7] [(1,2),(1,3),(1,4),(1,5),(1,7),(2,3),(2,4),(2,5),(2,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨105,.initial (.switch [1,2,3,4,5,8] [(1,2),(1,3),(1,4),(1,5),(1,8),(2,3),(2,4),(2,5),(2,8),(3,4),(3,5),(3,8),(4,5),(4,8),(5,8)])⟩,
⟨106,.initial (.switch [1,2,3,4,6,7] [(1,2),(1,3),(1,4),(1,6),(1,7),(2,3),(2,4),(2,6),(2,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨107,.initial (.switch [1,2,3,4,6,8] [(1,2),(1,3),(1,4),(1,6),(1,8),(2,3),(2,4),(2,6),(2,8),(3,4),(3,6),(3,8),(4,6),(4,8),(6,8)])⟩,
⟨108,.initial (.switch [1,2,3,4,7,8] [(1,2),(1,3),(1,4),(1,7),(1,8),(2,3),(2,4),(2,7),(2,8),(3,4),(3,7),(3,8),(4,7),(4,8),(7,8)])⟩,
⟨109,.initial (.switch [1,2,3,5,6,7] [(1,2),(1,3),(1,5),(1,6),(1,7),(2,3),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨110,.initial (.switch [1,2,3,5,6,8] [(1,2),(1,3),(1,5),(1,6),(1,8),(2,3),(2,5),(2,6),(2,8),(3,5),(3,6),(3,8),(5,6),(5,8),(6,8)])⟩,
⟨111,.initial (.switch [1,2,3,5,7,8] [(1,2),(1,3),(1,5),(1,7),(1,8),(2,3),(2,5),(2,7),(2,8),(3,5),(3,7),(3,8),(5,7),(5,8),(7,8)])⟩,
⟨112,.initial (.switch [1,2,3,6,7,8] [(1,2),(1,3),(1,6),(1,7),(1,8),(2,3),(2,6),(2,7),(2,8),(3,6),(3,7),(3,8),(6,7),(6,8),(7,8)])⟩
]
def entries7 : List (Entry 9) := [
⟨113,.initial (.switch [1,2,4,5,6,7] [(1,2),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨114,.initial (.switch [1,2,4,5,6,8] [(1,2),(1,4),(1,5),(1,6),(1,8),(2,4),(2,5),(2,6),(2,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨115,.initial (.switch [1,2,4,5,7,8] [(1,2),(1,4),(1,5),(1,7),(1,8),(2,4),(2,5),(2,7),(2,8),(4,5),(4,7),(4,8),(5,7),(5,8),(7,8)])⟩,
⟨116,.initial (.switch [1,2,4,6,7,8] [(1,2),(1,4),(1,6),(1,7),(1,8),(2,4),(2,6),(2,7),(2,8),(4,6),(4,7),(4,8),(6,7),(6,8),(7,8)])⟩,
⟨117,.initial (.switch [1,2,5,6,7,8] [(1,2),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)])⟩,
⟨118,.initial (.switch [1,3,4,5,6,7] [(1,3),(1,4),(1,5),(1,6),(1,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨119,.initial (.switch [1,3,4,5,6,8] [(1,3),(1,4),(1,5),(1,6),(1,8),(3,4),(3,5),(3,6),(3,8),(4,5),(4,6),(4,8),(5,6),(5,8),(6,8)])⟩,
⟨120,.initial (.switch [1,3,4,5,7,8] [(1,3),(1,4),(1,5),(1,7),(1,8),(3,4),(3,5),(3,7),(3,8),(4,5),(4,7),(4,8),(5,7),(5,8),(7,8)])⟩,
⟨121,.initial (.switch [1,3,4,6,7,8] [(1,3),(1,4),(1,6),(1,7),(1,8),(3,4),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(6,7),(6,8),(7,8)])⟩,
⟨122,.initial (.switch [1,3,5,6,7,8] [(1,3),(1,5),(1,6),(1,7),(1,8),(3,5),(3,6),(3,7),(3,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)])⟩,
⟨123,.initial (.switch [1,4,5,6,7,8] [(1,4),(1,5),(1,6),(1,7),(1,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)])⟩,
⟨124,.derived ⟨0,309489732259885532407922944⟩ [.unit 51 53 false,.unit 50 52 false,.unit 54 69 false,.unit 18 3 false,.unit 22 4 false,.unit 25 5 false,.conflict 83]⟩,
⟨125,.derived ⟨0,1329248278504009256834116539939553280⟩ [.unit 56 71 false,.unit 55 70 false,.unit 54 69 false,.unit 58 87 false,.unit 57 86 false,.unit 59 103 false,.unit 50 52 false,.unit 51 53 false,.unit 52 54 false,.unit 53 55 false,.unit 124 8 false,.unit 67 24 true,.unit 39 19 false,.unit 43 20 false,.unit 46 21 false,.unit 48 22 false,.unit 49 23 false,.conflict 118]⟩,
⟨126,.derived ⟨10141436919715285404085007155200,0⟩ [.unit 66 7 true,.unit 65 6 true,.unit 62 3 true,.unit 16 54 false,.unit 17 55 false,.conflict 118]⟩,
⟨127,.derived ⟨10141436919715271893286124519424,4⟩ [.unit 60 1 true,.unit 66 7 true,.unit 65 6 true,.unit 64 5 true,.unit 63 4 true,.unit 1 18 false,.unit 9 36 false,.unit 10 37 false,.unit 11 38 false,.unit 12 39 false,.conflict 113]⟩,
⟨128,.derived ⟨72058693549555972,524288⟩ [.unit 60 1 true,.unit 61 18 true,.unit 2 3 false,.unit 29 35 false,.conflict 72]⟩
]
def entries8 : List (Entry 9) := [
⟨129,.derived ⟨0,1329248278504009256762058945918402560⟩ [.unit 60 1 true,.unit 125 56 false,.unit 56 71 false,.unit 55 70 false,.unit 54 69 false,.unit 58 87 false,.unit 57 86 false,.unit 59 103 false,.unit 43 20 false,.unit 46 21 false,.unit 48 22 false,.unit 49 23 false,.unit 7 8 false,.unit 63 4 true,.unit 64 5 true,.unit 127 2 false,.unit 61 18 true,.unit 34 40 false,.unit 128 19 false,.unit 62 3 true,.unit 15 53 false,.unit 14 52 false,.conflict 126]⟩,
⟨130,.derived ⟨0,1329248278504009256762058945901625344⟩ [.unit 57 86 false,.unit 54 69 false,.unit 55 70 false,.unit 129 24 false,.unit 67 8 true,.unit 22 4 false,.unit 25 5 false,.unit 27 6 false,.conflict 93]⟩,
⟨131,.derived ⟨0,1329248278504004534395576076256411904⟩ [.unit 58 87 false,.unit 57 86 false,.unit 59 103 false,.unit 25 5 false,.unit 27 6 false,.unit 28 7 false,.conflict 99]⟩,
⟨132,.derived ⟨4722366483969156841748,0⟩ [.unit 63 20 true,.unit 61 18 true,.unit 76 36 true,.conflict 30]⟩,
⟨133,.derived ⟨10141436915583201220775183908864,12⟩ [.unit 60 1 true,.unit 66 7 true,.unit 17 55 false,.unit 65 6 true,.unit 16 54 false,.unit 64 5 true,.unit 15 53 false,.unit 2 19 false,.unit 1 18 false,.unit 8 35 false,.unit 10 37 false,.unit 11 38 false,.unit 12 39 false,.conflict 109]⟩,
⟨134,.derived ⟨4722366482869645213972,0⟩ [.unit 67 24 true,.unit 61 18 true,.unit 132 40 true,.conflict 34]⟩,
⟨135,.derived ⟨10141436920305567703644829122832,0⟩ [.unit 67 24 true,.unit 63 20 true,.unit 134 2 true,.unit 133 3 false,.unit 62 19 true,.unit 35 52 false,.unit 39 56 false,.conflict 86]⟩,
⟨136,.derived ⟨260,524288⟩ [.unit 67 24 true,.unit 61 18 true,.unit 34 40 false,.unit 39 56 false,.conflict 128]⟩,
⟨137,.derived ⟨10141436917354088651851300864256,16⟩ [.unit 60 1 true,.unit 66 7 true,.unit 21 71 false,.unit 3 20 false,.unit 64 5 true,.unit 127 2 false,.unit 136 19 false,.unit 62 3 true,.unit 14 52 false,.unit 15 53 false,.conflict 126]⟩,
⟨138,.derived ⟨0,1329248278504004534395576076256411648⟩ [.unit 59 103 false,.unit 57 86 false,.unit 58 87 false,.unit 130 72 false,.unit 131 8 false,.unit 67 24 true,.unit 46 21 false,.unit 48 22 false,.unit 49 23 false,.unit 64 5 true,.unit 65 6 true,.unit 135 4 true,.unit 20 70 false,.unit 19 69 false,.conflict 137]⟩,
⟨139,.derived ⟨10141436915583201220775183909136,0⟩ [.unit 67 24 true,.unit 63 20 true,.unit 135 72 true,.conflict 43]⟩,
⟨140,.derived ⟨10141436915583201220775183909120,0⟩ [.unit 65 6 true,.unit 64 5 true,.unit 139 4 true,.unit 20 70 false,.unit 137 69 true,.conflict 19]⟩,
⟨141,.derived ⟨309485009821345068724781316,2097152⟩ [.unit 60 1 true,.unit 4 5 false,.unit 67 24 true,.unit 61 18 true,.unit 31 37 false,.unit 34 40 false,.conflict 79]⟩,
⟨142,.derived ⟨10141204801825835211973639274496,12⟩ [.unit 60 1 true,.unit 63 4 true,.unit 9 36 false,.unit 66 7 true,.unit 21 71 false,.unit 65 6 true,.unit 20 70 false,.unit 12 39 false,.unit 11 38 false,.unit 1 18 false,.unit 2 19 false,.unit 14 52 false,.unit 16 54 false,.unit 17 55 false,.unit 8 35 false,.conflict 106]⟩,
⟨143,.derived ⟨309485009821345068724781320,2097152⟩ [.unit 60 1 true,.unit 4 5 false,.unit 67 24 true,.unit 62 19 true,.unit 36 53 false,.unit 39 56 false,.conflict 89]⟩,
⟨144,.derived ⟨10141514286835656557042363007232,2097152⟩ [.unit 60 1 true,.unit 67 24 true,.unit 4 5 false,.unit 141 2 true,.unit 143 3 true,.unit 142 20 true,.unit 40 69 false,.unit 43 72 false,.unit 3 4 false,.conflict 95]⟩
]
def entries9 : List (Entry 9) := [
⟨145,.derived ⟨256,1329248278194519524574231007531630592⟩ [.unit 138 88 false,.unit 59 103 false,.unit 67 24 true,.unit 48 22 false,.unit 49 23 false,.unit 65 6 true,.unit 66 7 true,.unit 144 21 false,.unit 64 5 true,.unit 24 87 false,.unit 23 86 false,.conflict 140]⟩,
⟨146,.derived ⟨10141204801825835211973625643200,1048576⟩ [.unit 60 1 true,.unit 66 23 true,.unit 65 22 true,.unit 41 70 false,.unit 42 71 false,.unit 3 4 false,.conflict 96]⟩,
⟨147,.derived ⟨309485009821345068727926784,268⟩ [.unit 60 1 true,.unit 63 4 true,.unit 9 36 false,.unit 13 40 false,.unit 64 5 true,.unit 10 37 false,.unit 1 18 false,.unit 19 69 false,.unit 22 72 false,.unit 7 24 false,.unit 2 19 false,.unit 15 53 false,.unit 18 56 false,.unit 8 35 false,.unit 14 52 false,.conflict 105]⟩,
⟨148,.derived ⟨10141204801825835211973625643208,0⟩ [.unit 66 23 true,.unit 65 22 true,.unit 62 19 true,.unit 37 54 false,.unit 38 55 false,.conflict 90]⟩,
⟨149,.derived ⟨10141204801825835211973625643204,0⟩ [.unit 66 23 true,.unit 65 22 true,.unit 61 18 true,.unit 32 38 false,.unit 33 39 false,.conflict 80]⟩,
⟨150,.derived ⟨0,1329248278194519524574231007531630592⟩ [.unit 60 1 true,.unit 59 103 false,.unit 138 88 false,.unit 145 8 true,.unit 27 6 false,.unit 28 7 false,.unit 65 22 true,.unit 66 23 true,.unit 146 20 false,.unit 148 3 true,.unit 149 2 true,.unit 147 21 true,.unit 44 86 false,.unit 45 87 false,.unit 4 5 false,.conflict 99]⟩,
⟨151,.derived ⟨10141204801825835211973625643200,2097152⟩ [.unit 60 1 true,.unit 65 22 true,.unit 66 23 true,.unit 44 86 false,.unit 45 87 false,.unit 4 5 false,.conflict 99]⟩,
⟨152,.derived ⟨10141204801825835211973625643200,256⟩ [.unit 146 20 false,.unit 148 3 true,.unit 149 2 true,.unit 151 21 false,.unit 64 5 true,.unit 147 88 true,.conflict 25]⟩,
⟨153,.derived ⟨20282409603651670423947254431744,324⟩ [.unit 60 1 true,.unit 64 5 true,.unit 63 4 true,.unit 19 69 false,.unit 22 72 false,.unit 20 70 false,.unit 25 88 false,.unit 23 86 false,.unit 5 22 false,.unit 7 24 false,.unit 1 18 false,.unit 11 38 false,.unit 13 40 false,.unit 9 36 false,.unit 10 37 false,.conflict 114]⟩,
⟨154,.derived ⟨140,0⟩ [.unit 66 23 true,.unit 61 18 true,.unit 33 39 false,.unit 62 19 true,.unit 38 55 false,.unit 29 35 false,.conflict 71]⟩,
⟨155,.derived ⟨20282409603651670423947254431872,320⟩ [.unit 60 1 true,.unit 64 5 true,.unit 25 88 false,.unit 23 86 false,.unit 5 22 false,.unit 7 24 false,.unit 63 4 true,.unit 20 70 false,.unit 22 72 false,.unit 19 69 false,.unit 153 2 false,.unit 154 3 true,.unit 2 19 false,.unit 16 54 false,.unit 18 56 false,.unit 14 52 false,.unit 15 53 false,.conflict 119]⟩,
⟨156,.derived ⟨132,1048576⟩ [.unit 60 1 true,.unit 3 4 false,.unit 66 23 true,.unit 42 71 false,.unit 61 18 true,.unit 30 36 false,.unit 33 39 false,.conflict 75]⟩,
⟨157,.derived ⟨20282409603651670423947253383168,332⟩ [.unit 60 1 true,.unit 64 5 true,.unit 10 37 false,.unit 13 40 false,.unit 11 38 false,.unit 1 18 false,.unit 25 88 false,.unit 23 86 false,.unit 5 22 false,.unit 7 24 false,.unit 2 19 false,.unit 16 54 false,.unit 18 56 false,.unit 15 53 false,.unit 8 35 false,.conflict 110]⟩,
⟨158,.derived ⟨20282409603651670423947253383296,320⟩ [.unit 60 1 true,.unit 66 23 true,.unit 155 20 true,.unit 42 71 false,.unit 3 4 false,.unit 156 2 true,.unit 157 3 false,.unit 62 19 true,.unit 35 52 false,.unit 38 55 false,.conflict 85]⟩,
⟨159,.derived ⟨128,3145728⟩ [.unit 60 1 true,.unit 4 5 false,.unit 66 23 true,.unit 45 87 false,.unit 40 69 false,.unit 42 71 false,.unit 3 4 false,.conflict 94]⟩,
⟨160,.derived ⟨136,2097152⟩ [.unit 60 1 true,.unit 4 5 false,.unit 66 23 true,.unit 45 87 false,.unit 62 19 true,.unit 36 53 false,.unit 38 55 false,.conflict 88]⟩
]
def entries10 : List (Entry 9) := [
⟨161,.derived ⟨20282409603651670423947252334592,332⟩ [.unit 60 1 true,.unit 63 4 true,.unit 14 52 false,.unit 18 56 false,.unit 16 54 false,.unit 2 19 false,.unit 22 72 false,.unit 20 70 false,.unit 5 22 false,.unit 7 24 false,.unit 1 18 false,.unit 11 38 false,.unit 13 40 false,.unit 9 36 false,.unit 8 35 false,.conflict 107]⟩,
⟨162,.derived ⟨20282409603651670423947251286144,320⟩ [.unit 60 1 true,.unit 66 23 true,.unit 158 21 true,.unit 45 87 false,.unit 4 5 false,.unit 159 20 false,.unit 160 3 true,.unit 161 2 false,.unit 61 18 true,.unit 31 37 false,.unit 33 39 false,.conflict 78]⟩,
⟨163,.derived ⟨0,1329227995784915872903807060280344832⟩ [.unit 150 104 false,.unit 28 7 false,.unit 66 23 true,.unit 162 6 false,.unit 65 22 true,.unit 152 103 true,.conflict 47]⟩,
⟨164,.derived ⟨64,1329227995784915872903807060282441728⟩ [.unit 60 1 true,.unit 65 22 true,.unit 163 8 false,.unit 67 24 true,.unit 150 104 false,.unit 44 86 false,.unit 46 88 false,.unit 4 5 false,.conflict 100]⟩,
⟨165,.derived ⟨11534336,12⟩ [.unit 60 1 true,.unit 63 4 true,.unit 14 52 false,.unit 64 5 true,.unit 19 69 false,.unit 66 7 true,.unit 21 71 false,.unit 15 53 false,.unit 17 55 false,.unit 2 19 false,.unit 24 87 false,.unit 1 18 false,.unit 12 39 false,.unit 9 36 false,.unit 10 37 false,.unit 8 35 false,.conflict 104]⟩,
⟨166,.derived ⟨68,1329227995784915872903807060280344576⟩ [.unit 65 22 true,.unit 163 8 false,.unit 67 24 true,.unit 150 104 false,.unit 61 18 true,.unit 32 38 false,.unit 34 40 false,.conflict 81]⟩,
⟨167,.derived ⟨64,1329227995784915872903807060281393152⟩ [.unit 60 1 true,.unit 65 22 true,.unit 163 8 false,.unit 67 24 true,.unit 150 104 false,.unit 41 70 false,.unit 43 72 false,.unit 3 4 false,.conflict 97]⟩,
⟨168,.derived ⟨64,1329227995784915872903807060280344576⟩ [.unit 163 8 false,.unit 67 24 true,.unit 49 23 false,.unit 150 104 false,.unit 65 22 true,.unit 164 21 false,.unit 166 2 true,.unit 167 20 false,.unit 165 3 false,.unit 62 19 true,.unit 37 54 false,.unit 39 56 false,.conflict 91]⟩,
⟨169,.derived ⟨2097152,1329227995784915872903807060280344576⟩ [.unit 60 1 true,.unit 163 8 false,.unit 67 24 true,.unit 49 23 false,.unit 66 7 true,.unit 168 6 true,.unit 26 103 false,.unit 5 22 false,.unit 64 5 true,.unit 23 86 false,.unit 24 87 false,.conflict 140]⟩,
⟨170,.derived ⟨0,1329227995784915872903807060280344576⟩ [.unit 60 1 true,.unit 163 8 false,.unit 67 24 true,.unit 49 23 false,.unit 66 7 true,.unit 168 6 true,.unit 5 22 false,.unit 26 103 false,.unit 169 21 true,.unit 46 88 false,.conflict 144]⟩,
⟨171,.derived ⟨10141204801825835211973638226176,2097152⟩ [.unit 67 24 true,.unit 144 88 true,.conflict 46]⟩,
⟨172,.derived ⟨9437184,328⟩ [.unit 60 1 true,.unit 170 120 false,.unit 18 56 false,.unit 66 7 true,.unit 17 55 false,.unit 16 54 false,.unit 2 19 false,.unit 27 104 false,.unit 7 24 false,.unit 26 103 false,.unit 5 22 false,.unit 63 4 true,.unit 20 70 false,.unit 21 71 false,.unit 22 72 false,.unit 14 52 false,.conflict 121]⟩,
⟨173,.derived ⟨4,3145728⟩ [.unit 60 1 true,.unit 3 4 false,.unit 40 69 false,.unit 4 5 false,.unit 61 18 true,.unit 30 36 false,.unit 31 37 false,.conflict 73]⟩,
⟨174,.derived ⟨8388608,2097224⟩ [.unit 60 1 true,.unit 170 120 false,.unit 5 22 false,.unit 66 7 true,.unit 26 103 false,.unit 171 8 true,.unit 27 104 false,.unit 7 24 false,.unit 2 19 false,.unit 16 54 false,.unit 17 55 false,.unit 18 56 false,.unit 172 20 true,.unit 173 2 true,.unit 1 18 false,.unit 11 38 false,.unit 12 39 false,.unit 13 40 false,.unit 8 35 false,.conflict 112]⟩,
⟨175,.derived ⟨8,3145728⟩ [.unit 60 1 true,.unit 62 19 true,.unit 36 53 false,.unit 4 5 false,.unit 40 69 false,.unit 3 4 false,.unit 35 52 false,.conflict 83]⟩,
⟨176,.derived ⟨9437184,324⟩ [.unit 60 1 true,.unit 170 120 false,.unit 63 4 true,.unit 22 72 false,.unit 66 7 true,.unit 21 71 false,.unit 20 70 false,.unit 27 104 false,.unit 7 24 false,.unit 26 103 false,.unit 5 22 false,.unit 1 18 false,.unit 11 38 false,.unit 12 39 false,.unit 13 40 false,.unit 9 36 false,.conflict 116]⟩
]
def entries11 : List (Entry 9) := [
⟨177,.derived ⟨8388608,2097216⟩ [.unit 60 1 true,.unit 4 5 false,.unit 5 22 false,.unit 66 7 true,.unit 26 103 false,.unit 171 8 true,.unit 174 3 false,.unit 62 19 true,.unit 36 53 false,.unit 175 20 false,.unit 176 2 false,.unit 61 18 true,.unit 31 37 false,.unit 29 35 false,.conflict 69]⟩,
⟨178,.derived ⟨128,320⟩ [.unit 27 104 false,.conflict 162]⟩,
⟨179,.derived ⟨0,2097216⟩ [.unit 60 1 true,.unit 170 120 false,.unit 4 5 false,.unit 177 23 true,.unit 6 7 false,.unit 45 87 false,.unit 178 8 false,.unit 67 24 true,.unit 101 88 true,.conflict 46]⟩,
⟨180,.derived ⟨260,8388608⟩ [.unit 60 1 true,.unit 170 120 false,.unit 67 24 true,.unit 6 7 false,.unit 61 18 true,.unit 33 39 false,.unit 34 40 false,.conflict 82]⟩,
⟨181,.derived ⟨1048576,76⟩ [.unit 60 1 true,.unit 8 35 false,.unit 179 21 false,.unit 64 5 true,.unit 15 53 false,.unit 16 54 false,.unit 2 19 false,.unit 10 37 false,.unit 11 38 false,.unit 1 18 false,.unit 23 86 false,.unit 5 22 false,.unit 63 4 true,.unit 20 70 false,.unit 19 69 false,.unit 14 52 false,.unit 9 36 false,.conflict 103]⟩,
⟨182,.derived ⟨256,9437184⟩ [.unit 60 1 true,.unit 170 120 false,.unit 67 24 true,.unit 6 7 false,.unit 42 71 false,.unit 43 72 false,.unit 3 4 false,.conflict 98]⟩,
⟨183,.derived ⟨0,8388672⟩ [.unit 60 1 true,.unit 170 120 false,.unit 6 7 false,.unit 178 8 false,.unit 67 24 true,.unit 180 2 true,.unit 182 20 false,.unit 181 3 false,.unit 62 19 true,.unit 38 55 false,.unit 39 56 false,.conflict 92]⟩,
⟨184,.derived ⟨0,68⟩ [.unit 60 1 true,.unit 170 120 false,.unit 179 21 false,.unit 64 5 true,.unit 23 86 false,.unit 183 23 false,.unit 66 7 true,.unit 24 87 false,.unit 5 22 false,.unit 26 103 false,.unit 140 8 true,.unit 25 88 false,.unit 27 104 false,.unit 7 24 false,.unit 1 18 false,.unit 11 38 false,.unit 12 39 false,.unit 13 40 false,.unit 10 37 false,.conflict 117]⟩,
⟨185,.derived ⟨12,1048576⟩ [.unit 60 1 true,.unit 61 18 true,.unit 62 19 true,.unit 29 35 false,.unit 3 4 false,.unit 35 52 false,.unit 30 36 false,.conflict 68]⟩,
⟨186,.derived ⟨1048576,64⟩ [.unit 60 1 true,.unit 170 120 false,.unit 179 21 false,.unit 64 5 true,.unit 23 86 false,.unit 183 23 false,.unit 66 7 true,.unit 24 87 false,.unit 5 22 false,.unit 26 103 false,.unit 140 8 true,.unit 25 88 false,.unit 27 104 false,.unit 7 24 false,.unit 63 4 true,.unit 20 70 false,.unit 21 71 false,.unit 19 69 false,.unit 22 72 false,.conflict 123]⟩,
⟨187,.derived ⟨0,64⟩ [.unit 60 1 true,.unit 170 120 false,.unit 5 22 false,.unit 179 21 false,.unit 64 5 true,.unit 23 86 false,.unit 183 23 false,.unit 66 7 true,.unit 26 103 false,.unit 24 87 false,.unit 140 8 true,.unit 7 24 false,.unit 27 104 false,.unit 25 88 false,.unit 184 2 false,.unit 186 20 true,.unit 185 3 true,.unit 2 19 false,.unit 16 54 false,.unit 17 55 false,.unit 15 53 false,.unit 18 56 false,.conflict 122]⟩,
⟨188,.derived ⟨4194304,0⟩ [.unit 187 6 false,.conflict 65]⟩,
⟨189,.derived ⟨4,1048576⟩ [.unit 188 22 true,.unit 60 1 true,.unit 187 6 false,.unit 61 18 true,.unit 32 38 false,.unit 41 70 false,.unit 3 4 false,.unit 30 36 false,.conflict 74]⟩,
⟨190,.derived ⟨11534336,264⟩ [.unit 60 1 true,.unit 170 120 false,.unit 63 4 true,.unit 22 72 false,.unit 18 56 false,.unit 7 24 false,.unit 66 7 true,.unit 21 71 false,.unit 17 55 false,.unit 14 52 false,.unit 2 19 false,.unit 64 5 true,.unit 15 53 false,.unit 19 69 false,.unit 24 87 false,.unit 25 88 false,.conflict 120]⟩,
⟨191,.derived ⟨4,2097152⟩ [.unit 188 22 true,.unit 60 1 true,.unit 187 6 false,.unit 61 18 true,.unit 32 38 false,.unit 44 86 false,.unit 4 5 false,.unit 31 37 false,.conflict 77]⟩,
⟨192,.derived ⟨260,0⟩ [.unit 188 22 true,.unit 187 6 false,.unit 61 18 true,.unit 32 38 false,.unit 67 24 true,.unit 48 104 false,.unit 34 40 false,.conflict 81]⟩
]
def entries12 : List (Entry 9) := [
⟨193,.derived ⟨0,8388864⟩ [.unit 60 1 true,.unit 188 22 true,.unit 187 6 false,.unit 6 7 false,.unit 47 103 false,.conflict 152]⟩,
⟨194,.derived ⟨4,0⟩ [.unit 188 22 true,.unit 187 6 false,.unit 61 18 true,.unit 32 38 false,.unit 189 20 false,.unit 191 21 false,.unit 192 8 true,.unit 193 23 false,.unit 190 3 false,.unit 62 19 true,.unit 37 54 false,.unit 29 35 false,.conflict 70]⟩,
⟨195,.derived ⟨0,262144⟩ [.unit 194 2 true,.unit 60 1 true,.conflict 1]⟩,
⟨196,.derived ⟨11534336,256⟩ [.unit 60 1 true,.unit 194 2 true,.unit 170 120 false,.unit 195 18 false,.unit 13 40 false,.unit 63 4 true,.unit 22 72 false,.unit 7 24 false,.unit 66 7 true,.unit 12 39 false,.unit 21 71 false,.unit 9 36 false,.unit 64 5 true,.unit 19 69 false,.unit 10 37 false,.unit 24 87 false,.unit 25 88 false,.conflict 115]⟩,
⟨197,.derived ⟨8,2097152⟩ [.unit 188 22 true,.unit 60 1 true,.unit 187 6 false,.unit 62 19 true,.unit 37 54 false,.unit 44 86 false,.unit 4 5 false,.unit 36 53 false,.conflict 87]⟩,
⟨198,.derived ⟨264,0⟩ [.unit 188 22 true,.unit 187 6 false,.unit 62 19 true,.unit 37 54 false,.unit 67 24 true,.unit 48 104 false,.unit 39 56 false,.conflict 91]⟩,
⟨199,.derived ⟨1048584,0⟩ [.unit 197 21 false,.unit 198 8 true,.unit 193 23 false,.conflict 196]⟩,
⟨200,.derived ⟨9437184,256⟩ [.unit 60 1 true,.unit 194 2 true,.unit 170 120 false,.unit 195 18 false,.unit 66 7 true,.unit 12 39 false,.unit 63 4 true,.unit 21 71 false,.unit 199 3 true,.unit 17 55 false,.unit 14 52 false,.unit 8 35 false,.unit 2 19 false,.unit 9 36 false,.unit 7 24 false,.unit 22 72 false,.unit 13 40 false,.unit 18 56 false,.conflict 108]⟩,
⟨201,.derived ⟨9437184,8⟩ [.unit 187 6 false,.unit 188 22 true,.unit 60 1 true,.unit 194 2 true,.unit 165 21 true,.unit 44 86 false,.unit 4 5 false,.unit 200 8 false,.unit 67 24 true,.unit 48 104 false,.unit 46 88 false,.conflict 100]⟩,
⟨202,.derived ⟨0,8388608⟩ [.unit 60 1 true,.unit 170 120 false,.unit 187 6 false,.unit 188 22 true,.unit 6 7 false,.unit 47 103 false,.unit 193 8 false,.unit 67 24 true,.unit 102 104 true,.conflict 48]⟩,
⟨203,.derived ⟨128,0⟩ [.unit 202 23 false,.conflict 66]⟩,
⟨204,.derived ⟨0,549755813888⟩ [.unit 203 7 true,.unit 194 2 true,.conflict 12]⟩,
⟨205,.derived ⟨1048576,0⟩ [.unit 202 23 false,.unit 199 3 true,.conflict 201]⟩,
⟨206,.derived ⟨0,1180591620717411303424⟩ [.unit 205 20 true,.unit 188 22 true,.conflict 41]⟩,
⟨207,.derived ⟨0,16⟩ [.unit 205 20 true,.unit 60 1 true,.conflict 3]⟩,
⟨208,.derived ⟨256,0⟩ [.unit 188 22 true,.unit 205 20 true,.unit 207 4 false,.unit 206 70 false,.unit 187 6 false,.unit 67 24 true,.unit 48 104 false,.unit 43 72 false,.conflict 97]⟩
]
def entries13 : List (Entry 9) := [
⟨209,.derived ⟨0,16777216⟩ [.unit 208 8 true,.unit 60 1 true,.conflict 7]⟩,
⟨210,.derived ⟨0,1099511627776⟩ [.unit 208 8 true,.unit 194 2 true,.conflict 13]⟩,
⟨211,.derived ⟨2097152,8⟩ [.unit 60 1 true,.unit 194 2 true,.unit 208 8 true,.unit 203 7 true,.unit 170 120 false,.unit 204 39 false,.unit 210 40 false,.unit 195 18 false,.unit 209 24 false,.unit 202 23 false,.unit 18 56 false,.unit 17 55 false,.unit 8 35 false,.unit 2 19 false,.unit 64 5 true,.unit 10 37 false,.unit 25 88 false,.unit 15 53 false,.unit 24 87 false,.conflict 111]⟩,
⟨212,.derived ⟨0,2097152⟩ [.unit 188 22 true,.unit 60 1 true,.unit 205 20 true,.unit 207 4 false,.unit 206 70 false,.unit 187 6 false,.unit 44 86 false,.unit 4 5 false,.unit 40 69 false,.conflict 93]⟩,
⟨213,.derived ⟨0,8⟩ [.unit 212 21 false,.conflict 211]⟩,
⟨214,.derived ⟨524288,0⟩ [.unit 213 3 false,.conflict 62]⟩,
⟨215,.derived ⟨0,18014398509481984⟩ [.unit 214 19 true,.unit 188 22 true,.conflict 37]⟩,
⟨216,.derived ⟨0,4503599627370496⟩ [.unit 214 19 true,.unit 205 20 true,.conflict 35]⟩,
⟨217,.derived ⟨0,0⟩ [.unit 215 54 false,.unit 216 52 false,.unit 187 6 false,.unit 206 70 false,.unit 213 3 false,.unit 207 4 false,.conflict 84]⟩
]
def tree : Tree 9 := (.split 113 (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 81 (.split 65 (.bucket entries3) (.bucket entries4)) (.split 97 (.bucket entries5) (.bucket entries6)))) (.split 161 (.split 129 (.bucket entries7) (.split 145 (.bucket entries8) (.bucket entries9))) (.split 193 (.split 177 (.bucket entries10) (.bucket entries11)) (.split 209 (.bucket entries12) (.bucket entries13)))))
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
end UniformD91AllH57Seed18
end Erdos23SwitchSat
