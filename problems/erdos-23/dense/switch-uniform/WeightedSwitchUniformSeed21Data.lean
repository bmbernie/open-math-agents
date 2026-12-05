import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH57Seed11
def weights : List ℕ := [6,2,2,2,2,2,1,1,1,1]
def gain (i : Fin 10) : ℕ := weights.get i
def entries0 : List (Entry 10) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 6)⟩,
⟨6,.initial (.triangle 0 1 7)⟩,
⟨7,.initial (.triangle 0 1 8)⟩,
⟨8,.initial (.triangle 0 1 9)⟩,
⟨9,.initial (.triangle 0 2 3)⟩,
⟨10,.initial (.triangle 0 2 4)⟩,
⟨11,.initial (.triangle 0 2 5)⟩,
⟨12,.initial (.triangle 0 2 6)⟩,
⟨13,.initial (.triangle 0 2 7)⟩,
⟨14,.initial (.triangle 0 2 8)⟩,
⟨15,.initial (.triangle 0 2 9)⟩,
⟨16,.initial (.triangle 0 3 4)⟩
]
def entries1 : List (Entry 10) := [
⟨17,.initial (.triangle 0 3 5)⟩,
⟨18,.initial (.triangle 0 3 6)⟩,
⟨19,.initial (.triangle 0 3 7)⟩,
⟨20,.initial (.triangle 0 3 8)⟩,
⟨21,.initial (.triangle 0 3 9)⟩,
⟨22,.initial (.triangle 0 4 5)⟩,
⟨23,.initial (.triangle 0 4 6)⟩,
⟨24,.initial (.triangle 0 4 7)⟩,
⟨25,.initial (.triangle 0 4 8)⟩,
⟨26,.initial (.triangle 0 4 9)⟩,
⟨27,.initial (.triangle 0 5 6)⟩,
⟨28,.initial (.triangle 0 5 7)⟩,
⟨29,.initial (.triangle 0 5 8)⟩,
⟨30,.initial (.triangle 0 5 9)⟩,
⟨31,.initial (.triangle 0 7 8)⟩,
⟨32,.initial (.triangle 0 7 9)⟩
]
def entries2 : List (Entry 10) := [
⟨33,.initial (.triangle 0 8 9)⟩,
⟨34,.initial (.triangle 1 2 3)⟩,
⟨35,.initial (.triangle 1 2 4)⟩,
⟨36,.initial (.triangle 1 2 5)⟩,
⟨37,.initial (.triangle 1 2 7)⟩,
⟨38,.initial (.triangle 1 2 8)⟩,
⟨39,.initial (.triangle 1 2 9)⟩,
⟨40,.initial (.triangle 1 3 4)⟩,
⟨41,.initial (.triangle 1 3 5)⟩,
⟨42,.initial (.triangle 1 3 7)⟩,
⟨43,.initial (.triangle 1 3 8)⟩,
⟨44,.initial (.triangle 1 3 9)⟩,
⟨45,.initial (.triangle 1 4 5)⟩,
⟨46,.initial (.triangle 1 4 7)⟩,
⟨47,.initial (.triangle 1 4 8)⟩,
⟨48,.initial (.triangle 1 4 9)⟩
]
def entries3 : List (Entry 10) := [
⟨49,.initial (.triangle 1 5 7)⟩,
⟨50,.initial (.triangle 1 5 8)⟩,
⟨51,.initial (.triangle 1 5 9)⟩,
⟨52,.initial (.triangle 1 6 9)⟩,
⟨53,.initial (.triangle 1 7 8)⟩,
⟨54,.initial (.triangle 1 7 9)⟩,
⟨55,.initial (.triangle 1 8 9)⟩,
⟨56,.initial (.triangle 2 3 4)⟩,
⟨57,.initial (.triangle 2 3 5)⟩,
⟨58,.initial (.triangle 2 3 7)⟩,
⟨59,.initial (.triangle 2 3 8)⟩,
⟨60,.initial (.triangle 2 3 9)⟩,
⟨61,.initial (.triangle 2 4 5)⟩,
⟨62,.initial (.triangle 2 4 7)⟩,
⟨63,.initial (.triangle 2 4 8)⟩,
⟨64,.initial (.triangle 2 4 9)⟩
]
def entries4 : List (Entry 10) := [
⟨65,.initial (.triangle 2 5 7)⟩,
⟨66,.initial (.triangle 2 5 8)⟩,
⟨67,.initial (.triangle 2 5 9)⟩,
⟨68,.initial (.triangle 2 6 9)⟩,
⟨69,.initial (.triangle 2 7 8)⟩,
⟨70,.initial (.triangle 2 7 9)⟩,
⟨71,.initial (.triangle 2 8 9)⟩,
⟨72,.initial (.triangle 3 4 5)⟩,
⟨73,.initial (.triangle 3 4 7)⟩,
⟨74,.initial (.triangle 3 4 8)⟩,
⟨75,.initial (.triangle 3 4 9)⟩,
⟨76,.initial (.triangle 3 5 7)⟩,
⟨77,.initial (.triangle 3 5 8)⟩,
⟨78,.initial (.triangle 3 5 9)⟩,
⟨79,.initial (.triangle 3 6 8)⟩,
⟨80,.initial (.triangle 3 6 9)⟩
]
def entries5 : List (Entry 10) := [
⟨81,.initial (.triangle 3 7 9)⟩,
⟨82,.initial (.triangle 3 8 9)⟩,
⟨83,.initial (.triangle 4 5 7)⟩,
⟨84,.initial (.triangle 4 5 8)⟩,
⟨85,.initial (.triangle 4 5 9)⟩,
⟨86,.initial (.triangle 4 6 8)⟩,
⟨87,.initial (.triangle 4 6 9)⟩,
⟨88,.initial (.triangle 4 7 9)⟩,
⟨89,.initial (.triangle 4 8 9)⟩,
⟨90,.initial (.triangle 5 6 9)⟩,
⟨91,.initial (.triangle 5 7 8)⟩,
⟨92,.initial (.triangle 5 7 9)⟩,
⟨93,.initial (.triangle 5 8 9)⟩,
⟨94,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨95,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨96,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩
]
def entries6 : List (Entry 10) := [
⟨97,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨98,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨99,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨100,.initial (.switch [0,1,8] [(0,1),(0,8),(1,8)])⟩,
⟨101,.initial (.switch [0,1,9] [(0,1),(0,9),(1,9)])⟩,
⟨102,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨103,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨104,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨105,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨106,.initial (.switch [0,2,7] [(0,2),(0,7),(2,7)])⟩,
⟨107,.initial (.switch [0,2,8] [(0,2),(0,8),(2,8)])⟩,
⟨108,.initial (.switch [0,2,9] [(0,2),(0,9),(2,9)])⟩,
⟨109,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨110,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨111,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨112,.initial (.switch [0,3,7] [(0,3),(0,7),(3,7)])⟩
]
def entries7 : List (Entry 10) := [
⟨113,.initial (.switch [0,3,8] [(0,3),(0,8),(3,8)])⟩,
⟨114,.initial (.switch [0,3,9] [(0,3),(0,9),(3,9)])⟩,
⟨115,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨116,.initial (.switch [0,4,6] [(0,4),(0,6),(4,6)])⟩,
⟨117,.initial (.switch [0,4,7] [(0,4),(0,7),(4,7)])⟩,
⟨118,.initial (.switch [0,4,8] [(0,4),(0,8),(4,8)])⟩,
⟨119,.initial (.switch [0,4,9] [(0,4),(0,9),(4,9)])⟩,
⟨120,.initial (.switch [0,5,6] [(0,5),(0,6),(5,6)])⟩,
⟨121,.initial (.switch [0,5,7] [(0,5),(0,7),(5,7)])⟩,
⟨122,.initial (.switch [0,5,8] [(0,5),(0,8),(5,8)])⟩,
⟨123,.initial (.switch [0,5,9] [(0,5),(0,9),(5,9)])⟩,
⟨124,.initial (.switch [0,6,8,9] [(0,6),(0,8),(0,9),(6,8),(6,9),(8,9)])⟩,
⟨125,.initial (.switch [0,7,8,9] [(0,7),(0,8),(0,9),(7,8),(7,9),(8,9)])⟩,
⟨126,.initial (.switch [1,2,3,4,5] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨127,.initial (.switch [1,2,3,4,7] [(1,2),(1,3),(1,4),(1,7),(2,3),(2,4),(2,7),(3,4),(3,7),(4,7)])⟩,
⟨128,.initial (.switch [1,2,3,4,8] [(1,2),(1,3),(1,4),(1,8),(2,3),(2,4),(2,8),(3,4),(3,8),(4,8)])⟩
]
def entries8 : List (Entry 10) := [
⟨129,.initial (.switch [1,2,3,4,9] [(1,2),(1,3),(1,4),(1,9),(2,3),(2,4),(2,9),(3,4),(3,9),(4,9)])⟩,
⟨130,.initial (.switch [1,2,3,5,6] [(1,2),(1,3),(1,5),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)])⟩,
⟨131,.initial (.switch [1,2,3,5,8] [(1,2),(1,3),(1,5),(1,8),(2,3),(2,5),(2,8),(3,5),(3,8),(5,8)])⟩,
⟨132,.initial (.switch [1,2,3,5,9] [(1,2),(1,3),(1,5),(1,9),(2,3),(2,5),(2,9),(3,5),(3,9),(5,9)])⟩,
⟨133,.initial (.switch [1,2,4,5,6] [(1,2),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨134,.initial (.switch [1,2,4,5,8] [(1,2),(1,4),(1,5),(1,8),(2,4),(2,5),(2,8),(4,5),(4,8),(5,8)])⟩,
⟨135,.initial (.switch [1,2,4,5,9] [(1,2),(1,4),(1,5),(1,9),(2,4),(2,5),(2,9),(4,5),(4,9),(5,9)])⟩,
⟨136,.initial (.switch [1,3,4,5,7] [(1,3),(1,4),(1,5),(1,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨137,.initial (.switch [1,3,4,5,8] [(1,3),(1,4),(1,5),(1,8),(3,4),(3,5),(3,8),(4,5),(4,8),(5,8)])⟩,
⟨138,.initial (.switch [1,3,4,5,9] [(1,3),(1,4),(1,5),(1,9),(3,4),(3,5),(3,9),(4,5),(4,9),(5,9)])⟩,
⟨139,.initial (.switch [2,3,4,5,7] [(2,3),(2,4),(2,5),(2,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨140,.initial (.switch [2,3,4,5,8] [(2,3),(2,4),(2,5),(2,8),(3,4),(3,5),(3,8),(4,5),(4,8),(5,8)])⟩,
⟨141,.initial (.switch [2,3,4,5,9] [(2,3),(2,4),(2,5),(2,9),(3,4),(3,5),(3,9),(4,5),(4,9),(5,9)])⟩,
⟨142,.initial (.switch [1,2,3,7,8,9] [(1,2),(1,3),(1,7),(1,8),(1,9),(2,3),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(7,8),(7,9),(8,9)])⟩,
⟨143,.initial (.switch [1,2,4,7,8,9] [(1,2),(1,4),(1,7),(1,8),(1,9),(2,4),(2,7),(2,8),(2,9),(4,7),(4,8),(4,9),(7,8),(7,9),(8,9)])⟩,
⟨144,.initial (.switch [1,2,5,7,8,9] [(1,2),(1,5),(1,7),(1,8),(1,9),(2,5),(2,7),(2,8),(2,9),(5,7),(5,8),(5,9),(7,8),(7,9),(8,9)])⟩
]
def entries9 : List (Entry 10) := [
⟨145,.initial (.switch [1,3,4,7,8,9] [(1,3),(1,4),(1,7),(1,8),(1,9),(3,4),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(7,8),(7,9),(8,9)])⟩,
⟨146,.initial (.switch [1,3,5,7,8,9] [(1,3),(1,5),(1,7),(1,8),(1,9),(3,5),(3,7),(3,8),(3,9),(5,7),(5,8),(5,9),(7,8),(7,9),(8,9)])⟩,
⟨147,.initial (.switch [1,4,5,7,8,9] [(1,4),(1,5),(1,7),(1,8),(1,9),(4,5),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(7,8),(7,9),(8,9)])⟩,
⟨148,.initial (.switch [2,3,4,7,8,9] [(2,3),(2,4),(2,7),(2,8),(2,9),(3,4),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(7,8),(7,9),(8,9)])⟩,
⟨149,.initial (.switch [2,3,5,7,8,9] [(2,3),(2,5),(2,7),(2,8),(2,9),(3,5),(3,7),(3,8),(3,9),(5,7),(5,8),(5,9),(7,8),(7,9),(8,9)])⟩,
⟨150,.initial (.switch [2,4,5,7,8,9] [(2,4),(2,5),(2,7),(2,8),(2,9),(4,5),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(7,8),(7,9),(8,9)])⟩,
⟨151,.initial (.switch [3,4,5,7,8,9] [(3,4),(3,5),(3,7),(3,8),(3,9),(4,5),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(7,8),(7,9),(8,9)])⟩,
⟨152,.derived ⟨0,62⟩ [.unit 11 37 false,.unit 10 36 false,.unit 1 18 false,.unit 4 21 false,.unit 3 20 false,.unit 22 69 false,.unit 9 35 false,.unit 16 52 false,.unit 17 53 false,.unit 2 19 false,.conflict 126]⟩,
⟨153,.derived ⟨584,40564819207303340847894502572032⟩ [.unit 114 57 true,.unit 111 54 true,.conflict 80]⟩,
⟨154,.derived ⟨580,40564819207303340847894502572032⟩ [.unit 108 41 true,.unit 105 38 true,.conflict 68]⟩,
⟨155,.derived ⟨576,40564819207303340847894502572080⟩ [.unit 153 3 true,.unit 154 2 true,.unit 152 1 false,.unit 101 25 true,.unit 98 22 true,.conflict 52]⟩,
⟨156,.derived ⟨642,2658455991569831745807614120560689152⟩ [.unit 101 25 true,.unit 99 23 true,.conflict 54]⟩,
⟨157,.derived ⟨77371252455336267181195264,118⟩ [.unit 5 22 false,.unit 4 21 false,.unit 3 20 false,.unit 23 70 false,.unit 22 69 false,.unit 10 36 false,.unit 11 37 false,.unit 12 38 false,.unit 1 18 false,.conflict 133]⟩,
⟨158,.derived ⟨548,618970019642690137449562112⟩ [.unit 108 41 true,.unit 104 37 true,.conflict 67]⟩,
⟨159,.derived ⟨518,0⟩ [.unit 108 41 true,.unit 101 25 true,.unit 94 18 true,.conflict 39]⟩,
⟨160,.derived ⟨532,0⟩ [.unit 119 73 true,.unit 103 36 true,.unit 108 41 true,.conflict 64]⟩
]
def entries10 : List (Entry 10) := [
⟨161,.derived ⟨576,40564819207303340847894502572064⟩ [.unit 155 4 false,.unit 116 70 true,.unit 119 73 true,.conflict 87]⟩,
⟨162,.derived ⟨576,40564819207303340847894502572032⟩ [.unit 161 5 false,.unit 120 86 true,.unit 123 89 true,.conflict 90]⟩,
⟨163,.derived ⟨560,0⟩ [.unit 123 89 true,.unit 115 69 true,.unit 119 73 true,.conflict 85]⟩,
⟨164,.derived ⟨530,0⟩ [.unit 119 73 true,.unit 96 20 true,.unit 101 25 true,.conflict 48]⟩,
⟨165,.derived ⟨140,0⟩ [.unit 106 39 true,.unit 102 35 true,.unit 112 55 true,.conflict 58]⟩,
⟨166,.derived ⟨0,570⟩ [.unit 17 53 false,.unit 22 69 false,.unit 30 89 false,.unit 16 52 false,.unit 21 57 false,.unit 26 73 false,.unit 8 25 false,.unit 4 21 false,.unit 3 20 false,.unit 2 19 false,.conflict 138]⟩,
⟨167,.derived ⟨134,0⟩ [.unit 106 39 true,.unit 94 18 true,.unit 99 23 true,.conflict 37]⟩,
⟨168,.derived ⟨132,528⟩ [.unit 106 39 true,.unit 165 3 true,.unit 167 1 true,.unit 166 5 false,.unit 121 87 true,.unit 104 37 true,.conflict 65]⟩,
⟨169,.derived ⟨0,542⟩ [.unit 16 52 false,.unit 9 35 false,.unit 21 57 false,.unit 10 36 false,.unit 15 41 false,.unit 26 73 false,.unit 8 25 false,.unit 1 18 false,.unit 3 20 false,.unit 2 19 false,.conflict 129]⟩,
⟨170,.derived ⟨162,0⟩ [.unit 99 23 true,.unit 121 87 true,.unit 97 21 true,.conflict 49]⟩,
⟨171,.derived ⟨138,0⟩ [.unit 112 55 true,.unit 99 23 true,.unit 95 19 true,.conflict 42]⟩,
⟨172,.derived ⟨0,118⟩ [.unit 27 86 false,.conflict 157]⟩,
⟨173,.derived ⟨152,0⟩ [.unit 117 71 true,.unit 112 55 true,.unit 109 52 true,.conflict 73]⟩,
⟨174,.derived ⟨176,0⟩ [.unit 117 71 true,.unit 121 87 true,.unit 115 69 true,.conflict 83]⟩,
⟨175,.derived ⟨0,110⟩ [.unit 4 21 false,.unit 2 19 false,.unit 5 22 false,.unit 17 53 false,.unit 27 86 false,.unit 18 54 false,.unit 12 38 false,.unit 9 35 false,.unit 1 18 false,.unit 11 37 false,.conflict 130]⟩,
⟨176,.derived ⟨148,0⟩ [.unit 117 71 true,.unit 103 36 true,.unit 106 39 true,.conflict 62]⟩
]
def entries11 : List (Entry 10) := [
⟨177,.derived ⟨336,20282409603651670423947251286016⟩ [.unit 116 70 true,.unit 118 72 true,.conflict 86]⟩,
⟨178,.derived ⟨0,572⟩ [.unit 11 37 false,.unit 22 69 false,.unit 30 89 false,.unit 10 36 false,.unit 15 41 false,.unit 26 73 false,.unit 21 57 false,.unit 16 52 false,.unit 9 35 false,.unit 17 53 false,.conflict 141]⟩,
⟨179,.derived ⟨328,20282409603651670423947251286016⟩ [.unit 111 54 true,.unit 113 56 true,.conflict 79]⟩,
⟨180,.derived ⟨644,2658455991569831745807614120560689152⟩ [.unit 108 41 true,.unit 106 39 true,.conflict 70]⟩,
⟨181,.derived ⟨648,2658455991569831745807614120560689152⟩ [.unit 114 57 true,.unit 112 55 true,.conflict 81]⟩,
⟨182,.derived ⟨656,2658455991569831745807614120560689152⟩ [.unit 119 73 true,.unit 117 71 true,.conflict 88]⟩,
⟨183,.derived ⟨640,2658455991569831745807614120560689152⟩ [.unit 156 1 true,.unit 180 2 true,.unit 181 3 true,.unit 182 4 true,.unit 152 5 false,.unit 123 89 true,.unit 121 87 true,.conflict 92]⟩,
⟨184,.derived ⟨0,158⟩ [.unit 16 52 false,.unit 9 35 false,.unit 19 55 false,.unit 10 36 false,.unit 13 39 false,.unit 24 71 false,.unit 6 23 false,.unit 3 20 false,.unit 1 18 false,.unit 2 19 false,.conflict 127]⟩,
⟨185,.derived ⟨546,0⟩ [.unit 123 89 true,.unit 101 25 true,.unit 97 21 true,.conflict 51]⟩,
⟨186,.derived ⟨544,144⟩ [.unit 123 89 true,.unit 158 2 true,.unit 185 1 true,.unit 184 3 false,.unit 114 57 true,.unit 110 53 true,.conflict 78]⟩,
⟨187,.derived ⟨0,310⟩ [.unit 14 40 false,.unit 11 37 false,.unit 10 36 false,.unit 25 72 false,.unit 29 88 false,.unit 22 69 false,.unit 3 20 false,.unit 1 18 false,.unit 7 24 false,.unit 4 21 false,.conflict 134]⟩,
⟨188,.derived ⟨522,0⟩ [.unit 114 57 true,.unit 101 25 true,.unit 95 19 true,.conflict 44]⟩,
⟨189,.derived ⟨520,174224571863520493293247799005065324265520⟩ [.unit 114 57 true,.unit 82 56 false,.unit 113 8 true,.unit 188 1 true,.unit 187 2 false,.unit 108 41 true,.unit 102 35 true,.conflict 60]⟩,
⟨190,.derived ⟨0,186⟩ [.unit 17 53 false,.unit 16 52 false,.unit 19 55 false,.unit 28 87 false,.unit 22 69 false,.unit 24 71 false,.unit 6 23 false,.unit 3 20 false,.unit 4 21 false,.unit 2 19 false,.conflict 136]⟩,
⟨191,.derived ⟨536,0⟩ [.unit 119 73 true,.unit 114 57 true,.unit 109 52 true,.conflict 75]⟩,
⟨192,.derived ⟨528,174224571863520493293247799005065324265472⟩ [.unit 119 73 true,.unit 160 2 true,.unit 163 5 true,.unit 164 1 true,.unit 89 72 false,.unit 11 37 false,.unit 1 18 false,.unit 4 21 false,.unit 118 8 true,.unit 29 88 false,.unit 7 24 false,.unit 14 40 false,.unit 191 3 true,.unit 17 53 false,.unit 9 35 false,.unit 2 19 false,.unit 20 56 false,.conflict 131]⟩
]
def entries12 : List (Entry 10) := [
⟨193,.derived ⟨0,558⟩ [.unit 9 35 false,.unit 11 37 false,.unit 15 41 false,.unit 17 53 false,.unit 30 89 false,.unit 21 57 false,.unit 8 25 false,.unit 4 21 false,.unit 2 19 false,.unit 1 18 false,.conflict 132]⟩,
⟨194,.derived ⟨274,0⟩ [.unit 118 72 true,.unit 96 20 true,.unit 100 24 true,.conflict 47]⟩,
⟨195,.derived ⟨276,0⟩ [.unit 118 72 true,.unit 103 36 true,.unit 107 40 true,.conflict 63]⟩,
⟨196,.derived ⟨304,0⟩ [.unit 118 72 true,.unit 115 69 true,.unit 122 88 true,.conflict 84]⟩,
⟨197,.derived ⟨16,174224571863520493293247799005065324265472⟩ [.unit 192 9 true,.unit 33 8 false,.unit 118 72 true,.unit 194 1 true,.unit 195 2 true,.unit 196 5 true,.unit 193 3 false,.unit 109 52 true,.unit 113 56 true,.conflict 74]⟩,
⟨198,.derived ⟨0,566⟩ [.unit 11 37 false,.unit 10 36 false,.unit 15 41 false,.unit 22 69 false,.unit 30 89 false,.unit 26 73 false,.unit 8 25 false,.unit 3 20 false,.unit 4 21 false,.unit 1 18 false,.conflict 135]⟩,
⟨199,.derived ⟨266,0⟩ [.unit 113 56 true,.unit 95 19 true,.unit 100 24 true,.conflict 43]⟩,
⟨200,.derived ⟨268,0⟩ [.unit 113 56 true,.unit 102 35 true,.unit 107 40 true,.conflict 59]⟩,
⟨201,.derived ⟨264,528⟩ [.unit 113 56 true,.unit 199 1 true,.unit 200 2 true,.unit 198 5 false,.unit 122 88 true,.unit 110 53 true,.conflict 77]⟩,
⟨202,.derived ⟨290,0⟩ [.unit 122 88 true,.unit 97 21 true,.unit 100 24 true,.conflict 50]⟩,
⟨203,.derived ⟨288,528⟩ [.unit 201 3 true,.unit 122 88 true,.unit 202 1 true,.unit 169 2 false,.unit 107 40 true,.unit 104 37 true,.conflict 66]⟩,
⟨204,.derived ⟨256,528⟩ [.unit 201 3 true,.unit 203 5 true,.unit 166 1 false,.unit 178 2 false,.unit 100 24 true,.unit 94 18 true,.unit 107 40 true,.conflict 38]⟩,
⟨205,.derived ⟨0,174224571863520493293247799005065324265984⟩ [.unit 197 4 true,.unit 33 8 false,.conflict 204]⟩,
⟨206,.derived ⟨260,174224571863520493293247799005065324265472⟩ [.unit 205 9 false,.unit 108 41 true,.unit 107 40 true,.conflict 71]⟩,
⟨207,.derived ⟨258,174224571863520493293247799005065324265472⟩ [.unit 205 9 false,.unit 101 25 true,.unit 100 24 true,.conflict 55]⟩,
⟨208,.derived ⟨256,174224571863520493293247799005065324265504⟩ [.unit 207 1 true,.unit 206 2 true,.unit 205 9 false,.unit 197 4 true,.unit 189 3 true,.conflict 152]⟩
]
def entries13 : List (Entry 10) := [
⟨209,.derived ⟨256,174224571863520493293247799005065324265472⟩ [.unit 205 9 false,.unit 208 5 false,.unit 123 89 true,.unit 122 88 true,.conflict 93]⟩,
⟨210,.derived ⟨32,174224571863520493293247799005065324265480⟩ [.unit 209 8 true,.unit 205 9 false,.unit 185 1 true,.unit 7 24 false,.unit 123 89 true,.unit 158 2 true,.unit 1 18 false,.unit 197 4 true,.unit 3 20 false,.unit 14 40 false,.unit 10 36 false,.unit 25 72 false,.unit 16 52 false,.unit 20 56 false,.unit 9 35 false,.unit 2 19 false,.conflict 128]⟩,
⟨211,.derived ⟨32,174224571863520493293247799005065324265472⟩ [.unit 205 9 false,.unit 123 89 true,.unit 210 3 false,.unit 114 57 true,.unit 110 53 true,.conflict 78]⟩,
⟨212,.derived ⟨0,174224571863520493293247799005065324265476⟩ [.unit 209 8 true,.unit 205 9 false,.unit 197 4 true,.unit 211 5 true,.unit 189 3 true,.unit 20 56 false,.unit 16 52 false,.unit 29 88 false,.unit 17 53 false,.unit 22 69 false,.unit 25 72 false,.unit 10 36 false,.unit 14 40 false,.unit 11 37 false,.unit 9 35 false,.conflict 140]⟩,
⟨213,.derived ⟨0,174224571863520493293247799005065324265472⟩ [.unit 197 4 true,.unit 205 9 false,.unit 209 8 true,.unit 25 72 false,.unit 211 5 true,.unit 22 69 false,.unit 189 3 true,.unit 17 53 false,.unit 29 88 false,.unit 16 52 false,.unit 20 56 false,.unit 212 2 false,.unit 159 1 true,.unit 3 20 false,.unit 7 24 false,.unit 4 21 false,.unit 2 19 false,.conflict 137]⟩,
⟨214,.derived ⟨0,314⟩ [.unit 25 72 false,.unit 16 52 false,.unit 22 69 false,.unit 20 56 false,.unit 29 88 false,.unit 17 53 false,.unit 3 20 false,.unit 7 24 false,.unit 4 21 false,.unit 2 19 false,.conflict 137]⟩,
⟨215,.derived ⟨4,312⟩ [.unit 213 137 false,.unit 20 56 false,.unit 29 88 false,.unit 17 53 false,.unit 22 69 false,.unit 16 52 false,.unit 25 72 false,.unit 214 1 false,.unit 159 9 true,.unit 167 7 true,.unit 26 73 false,.unit 30 89 false,.unit 21 57 false,.unit 31 120 false,.unit 32 121 false,.unit 28 87 false,.unit 19 55 false,.unit 24 71 false,.conflict 151]⟩,
⟨216,.derived ⟨22,0⟩ [.unit 103 36 true,.unit 96 20 true,.unit 94 18 true,.conflict 35]⟩,
⟨217,.derived ⟨4,296⟩ [.unit 213 137 false,.unit 20 56 false,.unit 29 88 false,.unit 17 53 false,.unit 215 4 false,.unit 160 9 true,.unit 176 7 true,.unit 30 89 false,.unit 21 57 false,.unit 31 120 false,.unit 32 121 false,.unit 28 87 false,.unit 19 55 false,.unit 216 1 true,.unit 8 25 false,.unit 7 24 false,.unit 4 21 false,.unit 2 19 false,.unit 6 23 false,.conflict 146]⟩,
⟨218,.derived ⟨0,298⟩ [.unit 217 2 true,.unit 9 35 false,.unit 11 37 false,.unit 14 40 false,.unit 20 56 false,.unit 29 88 false,.unit 17 53 false,.unit 1 18 false,.unit 7 24 false,.unit 4 21 false,.unit 2 19 false,.conflict 131]⟩,
⟨219,.derived ⟨2658455991569831745807614120560689152,936⟩ [.unit 213 137 false,.unit 217 2 true,.unit 15 41 false,.unit 21 57 false,.unit 30 89 false,.unit 9 35 false,.unit 11 37 false,.unit 14 40 false,.unit 20 56 false,.unit 29 88 false,.unit 17 53 false,.unit 31 120 false,.unit 13 39 false,.unit 28 87 false,.unit 19 55 false,.conflict 149]⟩,
⟨220,.derived ⟨146,0⟩ [.unit 96 20 true,.unit 117 71 true,.unit 99 23 true,.conflict 46]⟩,
⟨221,.derived ⟨16,296⟩ [.unit 218 1 false,.unit 164 9 true,.unit 220 7 true,.unit 32 121 false,.conflict 219]⟩,
⟨222,.derived ⟨0,296⟩ [.unit 17 53 false,.unit 29 88 false,.unit 20 56 false,.unit 217 2 true,.unit 14 40 false,.unit 11 37 false,.unit 9 35 false,.unit 221 4 true,.unit 22 69 false,.unit 16 52 false,.unit 25 72 false,.unit 10 36 false,.conflict 140]⟩,
⟨223,.derived ⟨0,188⟩ [.unit 10 36 false,.unit 9 35 false,.unit 11 37 false,.unit 16 52 false,.unit 22 69 false,.unit 17 53 false,.unit 13 39 false,.unit 28 87 false,.unit 19 55 false,.unit 24 71 false,.conflict 139]⟩,
⟨224,.derived ⟨0,60⟩ [.unit 213 137 false,.unit 222 8 false,.unit 204 9 false,.unit 152 1 false,.unit 100 24 true,.unit 223 7 false,.unit 99 23 true,.unit 53 120 false,.unit 183 121 false,.conflict 125]⟩
]
def entries14 : List (Entry 10) := [
⟨225,.derived ⟨0,56⟩ [.unit 213 137 false,.unit 222 8 false,.unit 204 9 false,.unit 224 2 false,.unit 107 40 true,.unit 159 1 true,.unit 190 7 false,.unit 183 121 false,.unit 106 39 true,.unit 125 120 true,.conflict 69]⟩,
⟨226,.derived ⟨0,40⟩ [.unit 213 137 false,.unit 222 8 false,.unit 225 4 false,.unit 194 1 true,.unit 195 2 true,.unit 193 9 false,.unit 175 6 false,.unit 162 105 false,.unit 177 104 false,.conflict 124]⟩,
⟨227,.derived ⟨280,0⟩ [.unit 109 52 true,.unit 113 56 true,.unit 118 72 true,.conflict 74]⟩,
⟨228,.derived ⟨16,38⟩ [.unit 213 137 false,.unit 226 3 false,.unit 227 8 true,.unit 14 40 false,.unit 191 9 true,.unit 15 41 false,.unit 173 7 true,.unit 13 39 false,.unit 11 37 false,.unit 31 120 false,.unit 29 88 false,.unit 30 89 false,.unit 28 87 false,.unit 32 121 false,.unit 1 18 false,.unit 7 24 false,.unit 4 21 false,.unit 6 23 false,.unit 8 25 false,.conflict 144]⟩,
⟨229,.derived ⟨26,0⟩ [.unit 109 52 true,.unit 96 20 true,.unit 95 19 true,.conflict 40]⟩,
⟨230,.derived ⟨16,32⟩ [.unit 226 3 false,.unit 109 52 true,.unit 229 1 true,.unit 228 2 false,.unit 102 35 true,.unit 103 36 true,.conflict 56]⟩,
⟨231,.derived ⟨4,546⟩ [.unit 213 137 false,.unit 226 3 false,.unit 165 7 true,.unit 6 23 false,.unit 4 21 false,.unit 200 8 true,.unit 7 24 false,.unit 230 4 true,.unit 3 20 false,.unit 25 72 false,.unit 31 120 false,.unit 29 88 false,.unit 24 71 false,.unit 28 87 false,.unit 22 69 false,.unit 26 73 false,.unit 30 89 false,.unit 32 121 false,.unit 8 25 false,.conflict 147]⟩,
⟨232,.derived ⟨524,0⟩ [.unit 102 35 true,.unit 114 57 true,.unit 108 41 true,.conflict 60]⟩,
⟨233,.derived ⟨4,32⟩ [.unit 226 3 false,.unit 102 35 true,.unit 232 9 true,.unit 231 1 false,.unit 95 19 true,.unit 94 18 true,.conflict 34]⟩,
⟨234,.derived ⟨2,32⟩ [.unit 213 137 false,.unit 230 4 true,.unit 233 2 true,.unit 10 36 false,.unit 11 37 false,.unit 22 69 false,.unit 226 3 false,.unit 171 7 true,.unit 188 9 true,.unit 199 8 true,.unit 28 87 false,.unit 24 71 false,.unit 13 39 false,.unit 26 73 false,.unit 30 89 false,.unit 32 121 false,.unit 15 41 false,.unit 29 88 false,.unit 31 120 false,.unit 25 72 false,.unit 14 40 false,.conflict 150]⟩,
⟨235,.derived ⟨0,32⟩ [.unit 213 137 false,.unit 226 3 false,.unit 230 4 true,.unit 233 2 true,.unit 234 1 true,.unit 187 8 false,.unit 198 9 false,.unit 172 6 false,.unit 153 105 false,.unit 179 104 false,.conflict 124]⟩,
⟨236,.derived ⟨136,0⟩ [.unit 235 5 false,.unit 121 87 true,.unit 110 53 true,.unit 112 55 true,.conflict 76]⟩,
⟨237,.derived ⟨512,262⟩ [.unit 235 5 false,.unit 163 4 true,.unit 186 7 false,.unit 236 3 true,.unit 16 52 false,.unit 2 19 false,.unit 9 35 false,.unit 3 20 false,.unit 10 36 false,.unit 1 18 false,.unit 20 56 false,.unit 25 72 false,.unit 14 40 false,.unit 7 24 false,.conflict 128]⟩,
⟨238,.derived ⟨512,6⟩ [.unit 235 5 false,.unit 213 137 false,.unit 163 4 true,.unit 186 7 false,.unit 183 121 false,.unit 121 87 true,.unit 237 8 false,.unit 122 88 true,.unit 125 120 true,.conflict 91]⟩,
⟨239,.derived ⟨0,22⟩ [.unit 213 137 false,.unit 238 9 true,.unit 8 25 false,.unit 15 41 false,.unit 1 18 false,.unit 10 36 false,.unit 3 20 false,.unit 26 73 false,.unit 204 8 true,.unit 169 3 false,.unit 25 72 false,.unit 14 40 false,.unit 7 24 false,.unit 236 7 true,.unit 24 71 false,.unit 13 39 false,.unit 6 23 false,.unit 32 121 false,.unit 31 120 false,.conflict 143]⟩,
⟨240,.derived ⟨24,0⟩ [.unit 235 5 false,.unit 115 69 true,.unit 110 53 true,.unit 109 52 true,.conflict 72]⟩
]
def entries15 : List (Entry 10) := [
⟨241,.derived ⟨0,6⟩ [.unit 213 137 false,.unit 235 5 false,.unit 1 18 false,.unit 238 9 true,.unit 15 41 false,.unit 8 25 false,.unit 239 4 false,.unit 174 7 true,.unit 196 8 true,.unit 13 39 false,.unit 6 23 false,.unit 32 121 false,.unit 31 120 false,.unit 14 40 false,.unit 7 24 false,.unit 240 3 true,.unit 9 35 false,.unit 2 19 false,.unit 21 57 false,.unit 19 55 false,.unit 20 56 false,.conflict 142]⟩,
⟨242,.derived ⟨18,0⟩ [.unit 235 5 false,.unit 97 21 true,.unit 115 69 true,.unit 96 20 true,.conflict 45]⟩,
⟨243,.derived ⟨0,12⟩ [.unit 235 5 false,.unit 213 137 false,.unit 241 1 false,.unit 202 8 true,.unit 242 4 true,.unit 25 72 false,.unit 170 7 true,.unit 24 71 false,.unit 185 9 true,.unit 26 73 false,.unit 10 36 false,.unit 14 40 false,.unit 15 41 false,.unit 31 120 false,.unit 32 121 false,.unit 13 39 false,.unit 9 35 false,.unit 16 52 false,.unit 21 57 false,.unit 19 55 false,.unit 20 56 false,.conflict 148]⟩,
⟨244,.derived ⟨0,4⟩ [.unit 235 5 false,.unit 241 1 false,.unit 97 21 true,.unit 243 3 false,.unit 110 53 true,.unit 95 19 true,.conflict 41]⟩,
⟨245,.derived ⟨137438953472,0⟩ [.unit 244 2 false,.unit 235 5 false,.conflict 104]⟩,
⟨246,.derived ⟨8,0⟩ [.unit 235 5 false,.unit 244 2 false,.unit 245 37 true,.unit 110 53 true,.unit 102 35 true,.conflict 57]⟩,
⟨247,.derived ⟨2,0⟩ [.unit 235 5 false,.unit 244 2 false,.unit 245 37 true,.unit 97 21 true,.unit 94 18 true,.conflict 36]⟩,
⟨248,.derived ⟨0,524288⟩ [.unit 247 1 true,.unit 246 3 true,.conflict 2]⟩,
⟨249,.derived ⟨0,528⟩ [.unit 244 2 false,.unit 246 3 true,.unit 247 1 true,.unit 213 137 false,.unit 248 19 false,.unit 3 20 false,.unit 16 52 false,.unit 168 7 true,.unit 26 73 false,.unit 204 8 true,.unit 21 57 false,.unit 8 25 false,.unit 32 121 false,.unit 31 120 false,.unit 24 71 false,.unit 19 55 false,.unit 6 23 false,.unit 25 72 false,.unit 20 56 false,.unit 7 24 false,.conflict 145]⟩,
⟨250,.derived ⟨512,0⟩ [.unit 244 2 false,.unit 235 5 false,.unit 123 89 true,.conflict 158]⟩,
⟨251,.derived ⟨0,16⟩ [.unit 250 9 true,.conflict 249]⟩,
⟨252,.derived ⟨590295810358705651712,0⟩ [.unit 251 4 false,.unit 235 5 false,.conflict 115]⟩,
⟨253,.derived ⟨68719476736,0⟩ [.unit 251 4 false,.unit 244 2 false,.conflict 103]⟩,
⟨254,.derived ⟨0,0⟩ [.unit 253 36 true,.unit 252 69 true,.unit 245 37 true,.conflict 61]⟩
]
def tree : Tree 10 := (.split 129 (.split 65 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.bucket entries3))) (.split 97 (.split 81 (.bucket entries4) (.bucket entries5)) (.split 113 (.bucket entries6) (.bucket entries7)))) (.split 193 (.split 161 (.split 145 (.bucket entries8) (.bucket entries9)) (.split 177 (.bucket entries10) (.bucket entries11))) (.split 225 (.split 209 (.bucket entries12) (.bucket entries13)) (.split 241 (.bucket entries14) (.bucket entries15)))))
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
end UniformD91AllH57Seed11
end Erdos23SwitchSat
