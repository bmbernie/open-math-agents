import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH58Seed00
def weights : List ℕ := [3,3,3,2,2,2,2]
def gain (i : Fin 7) : ℕ := weights.get i
def entries0 : List (Entry 7) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 1 6)⟩,
⟨6,.initial (.triangle 0 2 3)⟩,
⟨7,.initial (.triangle 0 2 4)⟩,
⟨8,.initial (.triangle 0 2 5)⟩,
⟨9,.initial (.triangle 0 2 6)⟩,
⟨10,.initial (.triangle 0 3 4)⟩,
⟨11,.initial (.triangle 0 3 5)⟩,
⟨12,.initial (.triangle 0 3 6)⟩,
⟨13,.initial (.triangle 0 4 5)⟩,
⟨14,.initial (.triangle 0 4 6)⟩,
⟨15,.initial (.triangle 0 5 6)⟩,
⟨16,.initial (.triangle 1 2 3)⟩
]
def entries1 : List (Entry 7) := [
⟨17,.initial (.triangle 1 2 4)⟩,
⟨18,.initial (.triangle 1 2 5)⟩,
⟨19,.initial (.triangle 1 2 6)⟩,
⟨20,.initial (.triangle 1 3 4)⟩,
⟨21,.initial (.triangle 1 3 5)⟩,
⟨22,.initial (.triangle 1 3 6)⟩,
⟨23,.initial (.triangle 1 4 5)⟩,
⟨24,.initial (.triangle 1 4 6)⟩,
⟨25,.initial (.triangle 1 5 6)⟩,
⟨26,.initial (.triangle 2 3 4)⟩,
⟨27,.initial (.triangle 2 3 5)⟩,
⟨28,.initial (.triangle 2 3 6)⟩,
⟨29,.initial (.triangle 2 4 5)⟩,
⟨30,.initial (.triangle 2 4 6)⟩,
⟨31,.initial (.triangle 2 5 6)⟩,
⟨32,.initial (.triangle 3 5 6)⟩
]
def entries2 : List (Entry 7) := [
⟨33,.initial (.triangle 4 5 6)⟩,
⟨34,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨35,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨36,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨37,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨38,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨39,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨40,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨41,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨42,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨43,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨44,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨45,.initial (.switch [1,2,5] [(1,2),(1,5),(2,5)])⟩,
⟨46,.initial (.switch [1,2,6] [(1,2),(1,6),(2,6)])⟩,
⟨47,.initial (.switch [0,1,3,4] [(0,3),(0,4),(1,3),(1,4),(3,4)])⟩,
⟨48,.initial (.switch [0,1,3,5] [(0,3),(0,5),(1,3),(1,5),(3,5)])⟩
]
def entries3 : List (Entry 7) := [
⟨49,.initial (.switch [0,1,3,6] [(0,1),(0,3),(0,6),(1,3),(3,6)])⟩,
⟨50,.initial (.switch [0,1,3,6] [(0,3),(0,6),(1,3),(1,6),(3,6)])⟩,
⟨51,.initial (.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨52,.initial (.switch [0,1,4,6] [(0,4),(0,6),(1,4),(1,6),(4,6)])⟩,
⟨53,.initial (.switch [0,1,5,6] [(0,5),(0,6),(1,5),(1,6),(5,6)])⟩,
⟨54,.initial (.switch [0,2,3,4] [(0,3),(0,4),(2,3),(2,4),(3,4)])⟩,
⟨55,.initial (.switch [0,2,3,5] [(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨56,.initial (.switch [0,2,3,6] [(0,2),(0,3),(0,6),(2,3),(3,6)])⟩,
⟨57,.initial (.switch [0,2,3,6] [(0,3),(0,6),(2,3),(2,6),(3,6)])⟩,
⟨58,.initial (.switch [0,2,4,5] [(0,2),(0,4),(0,5),(2,5),(4,5)])⟩,
⟨59,.initial (.switch [0,2,4,5] [(0,4),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨60,.initial (.switch [0,2,4,6] [(0,4),(0,6),(2,4),(2,6),(4,6)])⟩,
⟨61,.initial (.switch [0,2,5,6] [(0,5),(0,6),(2,5),(2,6),(5,6)])⟩,
⟨62,.initial (.switch [0,3,4,5] [(0,3),(0,4),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨63,.initial (.switch [0,3,5,6] [(0,3),(0,5),(0,6),(3,5),(3,6),(5,6)])⟩,
⟨64,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩
]
def entries4 : List (Entry 7) := [
⟨65,.initial (.switch [1,2,3,5] [(1,2),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨66,.initial (.switch [1,2,3,5] [(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨67,.initial (.switch [1,2,3,6] [(1,3),(1,6),(2,3),(2,6),(3,6)])⟩,
⟨68,.initial (.switch [1,2,4,5] [(1,2),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨69,.initial (.switch [1,2,4,5] [(1,4),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨70,.initial (.switch [1,2,4,6] [(1,4),(1,6),(2,4),(2,6),(4,6)])⟩,
⟨71,.initial (.switch [1,2,5,6] [(1,5),(1,6),(2,5),(2,6),(5,6)])⟩,
⟨72,.initial (.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)])⟩,
⟨73,.initial (.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)])⟩,
⟨74,.initial (.switch [1,3,5,6] [(1,3),(1,5),(1,6),(3,5),(3,6),(5,6)])⟩,
⟨75,.initial (.switch [1,4,5,6] [(1,4),(1,5),(1,6),(4,5),(4,6),(5,6)])⟩,
⟨76,.initial (.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨77,.initial (.switch [2,3,4,6] [(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)])⟩,
⟨78,.initial (.switch [2,3,5,6] [(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)])⟩,
⟨79,.initial (.switch [2,4,5,6] [(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨80,.initial (.switch [3,4,5,6] [(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩
]
def entries5 : List (Entry 7) := [
⟨81,.derived ⟨274882101312,0⟩ [.unit 46 18 true,.unit 38 1 true,.unit 42 2 true,.conflict 1]⟩,
⟨82,.derived ⟨590304817695399346232,0⟩ [.unit 62 52 true,.unit 59 36 true,.unit 55 35 true,.conflict 26]⟩,
⟨83,.derived ⟨590295810358707748912,262144⟩ [.unit 37 1 true,.unit 51 20 true,.unit 1 2 false,.unit 17 36 false,.conflict 40]⟩,
⟨84,.derived ⟨590295810358705651760,262144⟩ [.unit 83 21 true,.unit 18 37 false,.unit 58 2 true,.unit 59 36 true,.unit 1 1 false,.unit 17 20 false,.conflict 36]⟩,
⟨85,.derived ⟨0,1180591620992289210432⟩ [.unit 14 4 false,.unit 30 36 false,.unit 9 2 false,.conflict 40]⟩,
⟨86,.derived ⟨0,77372433046956984592498752⟩ [.unit 33 69 false,.unit 14 4 false,.unit 15 5 false,.unit 84 18 false,.unit 85 38 false,.unit 46 22 true,.unit 24 20 false,.unit 5 1 false,.conflict 36]⟩,
⟨87,.derived ⟨262160,77372433046956984596692992⟩ [.unit 86 6 false,.unit 33 69 false,.unit 24 20 false,.unit 25 21 false,.unit 44 36 true,.unit 45 37 true,.unit 51 5 true,.unit 30 38 false,.unit 8 2 false,.conflict 42]⟩,
⟨88,.derived ⟨262160,77372433046956984592498688⟩ [.unit 86 6 false,.unit 33 69 false,.unit 87 22 false,.unit 81 38 true,.unit 38 1 true,.unit 30 36 false,.unit 31 37 false,.unit 68 21 true,.unit 59 5 true,.conflict 4]⟩,
⟨89,.derived ⟨4194384,1180591620717411565568⟩ [.unit 81 38 true,.unit 38 1 true,.unit 30 36 false,.unit 1 2 false,.conflict 40]⟩,
⟨90,.derived ⟨80,1180591620717411565568⟩ [.unit 89 22 true,.unit 19 38 false,.unit 24 20 false,.unit 42 2 true,.unit 36 1 true,.conflict 1]⟩,
⟨91,.derived ⟨16,77372433046956984592498688⟩ [.unit 86 6 false,.unit 88 18 true,.conflict 90]⟩,
⟨92,.derived ⟨0,77372433046956984596955136⟩ [.unit 91 4 true,.unit 86 6 false,.unit 33 69 false,.unit 19 38 false,.unit 24 20 false,.unit 25 21 false,.unit 42 2 true,.unit 1 1 false,.unit 7 36 false,.unit 37 5 true,.unit 69 37 true,.conflict 8]⟩,
⟨93,.derived ⟨0,77372433046956984592760832⟩ [.unit 91 4 true,.unit 86 6 false,.unit 33 69 false,.unit 92 22 false,.unit 81 38 true,.unit 38 1 true,.unit 30 36 false,.unit 31 37 false,.unit 1 2 false,.unit 3 20 false,.unit 69 21 true,.unit 41 5 true,.conflict 4]⟩,
⟨94,.derived ⟨4456512,1180591620717411303440⟩ [.unit 81 38 true,.unit 38 1 true,.unit 30 36 false,.unit 3 20 false,.conflict 44]⟩,
⟨95,.derived ⟨262208,1180591620717411303440⟩ [.unit 94 22 true,.unit 24 20 false,.unit 44 36 true,.unit 30 38 false,.unit 7 2 false,.conflict 42]⟩,
⟨96,.derived ⟨0,77372433046956984592498688⟩ [.unit 86 6 false,.unit 91 4 true,.unit 93 18 false,.conflict 95]⟩
]
def entries6 : List (Entry 7) := [
⟨97,.derived ⟨2359360,77371252455336267181195280⟩ [.unit 45 37 true,.unit 31 38 false,.unit 42 2 true,.unit 7 36 false,.unit 8 5 false,.unit 44 20 true,.unit 37 1 true,.conflict 3]⟩,
⟨98,.derived ⟨262208,77371252455336267181195280⟩ [.unit 97 21 true,.unit 25 22 false,.unit 81 38 true,.unit 38 1 true,.unit 31 37 false,.unit 3 20 false,.unit 4 5 false,.unit 44 36 true,.unit 41 2 true,.conflict 7]⟩,
⟨99,.derived ⟨590304817557962489856,26⟩ [.unit 3 20 false,.unit 10 52 false,.unit 2 19 false,.conflict 72]⟩,
⟨100,.derived ⟨590304817557962489856,68719738898⟩ [.unit 3 20 false,.unit 1 2 false,.unit 99 3 false,.unit 39 35 true,.unit 26 52 false,.unit 16 19 false,.conflict 72]⟩,
⟨101,.derived ⟨4194368,77371252455336267181195280⟩ [.unit 98 18 true,.unit 81 38 true,.unit 38 1 true,.unit 31 37 false,.unit 1 2 false,.unit 3 20 false,.unit 41 5 true,.unit 13 69 false,.unit 4 21 false,.unit 69 36 true,.unit 100 53 true,.unit 32 54 false,.unit 11 3 false,.unit 50 19 true,.unit 56 35 true,.conflict 16]⟩,
⟨102,.derived ⟨64,77371252464343466435936272⟩ [.unit 101 22 true,.unit 25 21 false,.unit 98 18 true,.unit 19 38 false,.unit 42 2 true,.unit 1 1 false,.unit 37 5 true,.unit 32 54 false,.unit 11 3 false,.unit 49 19 true,.unit 57 35 true,.conflict 16]⟩,
⟨103,.derived ⟨590304817764118822912,1835008⟩ [.unit 16 35 false,.unit 20 52 false,.conflict 76]⟩,
⟨104,.derived ⟨64,77371252455336267181195280⟩ [.unit 98 18 true,.unit 101 22 true,.unit 19 38 false,.unit 25 21 false,.unit 42 2 true,.unit 1 1 false,.unit 7 36 false,.unit 37 5 true,.unit 13 69 false,.unit 8 37 false,.unit 69 20 true,.unit 102 53 false,.unit 103 19 false,.unit 66 35 true,.unit 35 3 true,.conflict 6]⟩,
⟨105,.derived ⟨1180591620717411303506,262144⟩ [.unit 36 20 true,.unit 38 22 true,.unit 19 38 false,.unit 17 36 false,.conflict 60]⟩,
⟨106,.derived ⟨66,77371252455336267181195264⟩ [.unit 104 4 false,.unit 96 70 false,.unit 38 22 true,.unit 25 21 false,.unit 37 5 true,.unit 105 18 false,.unit 34 2 true,.unit 45 37 true,.conflict 8]⟩,
⟨107,.derived ⟨262144,14⟩ [.unit 2 19 false,.unit 6 35 false,.conflict 43]⟩,
⟨108,.derived ⟨590304817557962489912,0⟩ [.unit 51 20 true,.unit 62 52 true,.unit 48 19 true,.conflict 20]⟩,
⟨109,.derived ⟨2359360,77371252455336267181195264⟩ [.unit 106 1 true,.unit 104 4 false,.unit 96 70 false,.unit 45 37 true,.unit 31 38 false,.unit 42 2 true,.unit 60 36 true,.unit 8 5 false,.unit 29 69 false,.unit 107 3 false,.unit 108 53 true,.unit 32 54 false,.unit 27 35 false,.conflict 57]⟩,
⟨110,.derived ⟨262208,77371252455336267181195264⟩ [.unit 106 1 true,.unit 104 4 false,.unit 96 70 false,.unit 109 21 true,.unit 25 22 false,.unit 4 5 false,.unit 81 38 true,.unit 52 20 true,.unit 31 37 false,.unit 23 69 false,.unit 58 2 true,.unit 107 3 false,.unit 82 53 true,.unit 32 54 false,.unit 21 19 false,.conflict 50]⟩,
⟨111,.derived ⟨64,77371252455336267181195264⟩ [.unit 96 70 false,.unit 104 4 false,.unit 106 1 true,.unit 110 18 true,.unit 1 2 false,.unit 40 36 true,.unit 42 38 true,.unit 17 20 false,.unit 19 22 false,.conflict 52]⟩,
⟨112,.derived ⟨52,262144⟩ [.unit 41 37 true,.unit 84 69 true,.unit 40 36 true,.conflict 29]⟩
]
def entries7 : List (Entry 7) := [
⟨113,.derived ⟨0,77371252455336267181457410⟩ [.unit 111 6 true,.unit 5 22 false,.unit 15 5 false,.unit 96 70 false,.unit 1 2 false,.unit 41 37 true,.unit 31 38 false,.unit 18 21 false,.unit 112 4 true,.unit 3 20 false,.unit 70 36 true,.unit 29 69 false,.unit 100 53 true,.unit 32 54 false,.unit 27 35 false,.unit 67 19 true,.unit 39 3 true,.conflict 2]⟩,
⟨114,.derived ⟨0,77371252455336542059102208⟩ [.unit 111 6 true,.unit 15 5 false,.unit 31 37 false,.unit 9 2 false,.conflict 41]⟩,
⟨115,.derived ⟨0,77371252455336267185389568⟩ [.unit 111 6 true,.unit 15 5 false,.unit 25 21 false,.unit 5 1 false,.conflict 37]⟩,
⟨116,.derived ⟨0,77371252455336267181195288⟩ [.unit 111 6 true,.unit 15 5 false,.unit 114 38 false,.unit 115 22 false,.unit 46 18 true,.unit 113 1 false,.unit 37 21 true,.unit 18 37 false,.unit 41 2 true,.unit 7 36 false,.unit 96 70 false,.unit 10 52 false,.unit 12 54 false,.unit 6 35 false,.conflict 77]⟩,
⟨117,.derived ⟨0,77371252455336267181195280⟩ [.unit 111 6 true,.unit 15 5 false,.unit 114 38 false,.unit 115 22 false,.unit 46 18 true,.unit 113 1 false,.unit 37 21 true,.unit 18 37 false,.unit 41 2 true,.unit 96 70 false,.unit 7 36 false,.unit 70 20 true,.unit 23 69 false,.unit 116 3 false,.unit 35 19 true,.unit 21 53 false,.conflict 103]⟩,
⟨118,.derived ⟨0,77371252455336267181195328⟩ [.unit 15 5 false,.unit 114 38 false,.unit 115 22 false,.unit 46 18 true,.unit 113 1 false,.unit 37 21 true,.unit 117 4 false,.unit 84 69 true,.unit 36 20 true,.conflict 23]⟩,
⟨119,.derived ⟨0,77371252455336267181195264⟩ [.unit 111 6 true,.conflict 118]⟩,
⟨120,.derived ⟨0,3932160⟩ [.unit 23 69 false,.unit 18 37 false,.unit 17 36 false,.unit 21 53 false,.conflict 103]⟩,
⟨121,.derived ⟨274877906962,2359360⟩ [.unit 119 86 false,.unit 36 20 true,.unit 17 36 false,.unit 40 2 true,.unit 18 37 false,.unit 23 69 false,.unit 84 5 true,.unit 120 19 false,.unit 35 3 true,.unit 11 53 false,.unit 12 54 false,.unit 6 35 false,.conflict 78]⟩,
⟨122,.derived ⟨274882101266,262144⟩ [.unit 119 86 false,.unit 81 6 true,.unit 36 20 true,.unit 17 36 false,.unit 40 2 true,.unit 121 21 false,.unit 71 37 true,.unit 37 5 true,.conflict 8]⟩,
⟨123,.derived ⟨4194304,106⟩ [.unit 119 86 false,.unit 4 21 false,.unit 11 53 false,.unit 12 54 false,.unit 2 19 false,.conflict 74]⟩,
⟨124,.derived ⟨274882101264,262144⟩ [.unit 119 86 false,.unit 81 6 true,.unit 122 1 true,.unit 1 2 false,.unit 112 5 true,.unit 40 36 true,.unit 4 21 false,.unit 17 20 false,.unit 71 37 true,.unit 29 69 false,.unit 123 3 false,.unit 39 35 true,.unit 26 52 false,.unit 27 53 false,.unit 16 19 false,.conflict 72]⟩,
⟨125,.derived ⟨274877906944,4456450⟩ [.unit 5 6 false,.unit 1 2 false,.conflict 42]⟩,
⟨126,.derived ⟨274877906944,6029312⟩ [.unit 17 36 false,.unit 24 70 false,.unit 16 35 false,.unit 20 52 false,.unit 22 54 false,.conflict 77]⟩,
⟨127,.derived ⟨274877906960,262144⟩ [.unit 119 86 false,.unit 124 22 true,.unit 125 1 false,.unit 36 20 true,.unit 24 70 false,.unit 17 36 false,.unit 105 6 true,.unit 40 2 true,.unit 121 21 false,.unit 37 5 true,.unit 8 37 false,.unit 126 19 false,.unit 35 3 true,.unit 11 53 false,.unit 12 54 false,.unit 6 35 false,.conflict 78]⟩,
⟨128,.derived ⟨2359298,0⟩ [.unit 34 2 true,.unit 37 5 true,.unit 45 37 true,.conflict 8]⟩
]
def entries8 : List (Entry 7) := [
⟨129,.derived ⟨0,7864320⟩ [.unit 119 86 false,.unit 23 69 false,.unit 24 70 false,.unit 20 52 false,.unit 22 54 false,.unit 21 53 false,.conflict 80]⟩,
⟨130,.derived ⟨262162,4194304⟩ [.unit 34 2 true,.unit 36 20 true,.unit 128 21 true,.unit 129 19 false,.unit 35 3 true,.unit 43 35 true,.conflict 6]⟩,
⟨131,.derived ⟨112,7340032⟩ [.unit 119 86 false,.unit 24 70 false,.unit 23 69 false,.conflict 64]⟩,
⟨132,.derived ⟨1835032,0⟩ [.unit 44 36 true,.unit 43 35 true,.unit 47 52 true,.conflict 26]⟩,
⟨133,.derived ⟨262168,6291456⟩ [.unit 119 86 false,.unit 130 1 true,.unit 5 6 false,.unit 4 5 false,.unit 131 20 false,.unit 132 19 true,.unit 22 54 false,.unit 21 53 false,.conflict 63]⟩,
⟨134,.derived ⟨3407920,0⟩ [.unit 45 37 true,.unit 44 36 true,.unit 51 69 true,.conflict 29]⟩,
⟨135,.derived ⟨274877906960,0⟩ [.unit 119 86 false,.unit 127 18 false,.unit 46 22 true,.unit 130 1 true,.unit 5 6 false,.unit 42 2 true,.unit 107 3 false,.unit 133 21 false,.unit 45 37 true,.unit 8 5 false,.unit 134 20 true,.unit 24 70 false,.unit 60 36 true,.unit 64 69 true,.conflict 29]⟩,
⟨136,.derived ⟨274878169088,2⟩ [.unit 46 22 true,.unit 135 4 true,.unit 5 6 false,.unit 3 20 false,.unit 42 2 true,.unit 44 36 true,.conflict 7]⟩,
⟨137,.derived ⟨274878169088,0⟩ [.unit 135 4 true,.unit 46 22 true,.unit 136 1 false,.unit 34 2 true,.unit 128 21 true,.unit 7 36 false,.unit 44 20 true,.unit 129 19 false,.unit 35 3 true,.unit 43 35 true,.conflict 6]⟩,
⟨138,.derived ⟨590295810564864081920,60⟩ [.unit 10 52 false,.unit 6 35 false,.unit 11 53 false,.conflict 76]⟩,
⟨139,.derived ⟨590295810839741988864,4194304⟩ [.unit 119 86 false,.unit 137 18 true,.unit 125 1 false,.unit 135 4 true,.unit 79 70 true,.unit 14 6 false,.unit 42 2 true,.unit 61 5 true,.unit 138 3 false,.unit 35 19 true,.unit 16 35 false,.unit 22 54 false,.conflict 57]⟩,
⟨140,.derived ⟨42,2359296⟩ [.unit 18 37 false,.unit 35 19 true,.unit 16 35 false,.unit 21 53 false,.conflict 55]⟩,
⟨141,.derived ⟨343597383680,6291456⟩ [.unit 119 86 false,.unit 137 18 true,.unit 125 1 false,.unit 18 37 false,.unit 135 4 true,.unit 139 69 true,.unit 13 5 false,.unit 61 6 true,.unit 41 2 true,.unit 14 70 false,.unit 140 3 true,.unit 10 52 false,.unit 6 35 false,.unit 12 54 false,.conflict 77]⟩,
⟨142,.derived ⟨0,120⟩ [.unit 119 86 false,.unit 13 69 false,.unit 14 70 false,.unit 10 52 false,.unit 11 53 false,.unit 12 54 false,.conflict 80]⟩,
⟨143,.derived ⟨274877906944,6291456⟩ [.unit 137 18 true,.unit 18 37 false,.unit 135 4 true,.unit 125 1 false,.unit 141 36 true,.unit 7 2 false,.unit 42 6 true,.unit 41 5 true,.unit 142 3 false,.unit 35 19 true,.unit 39 35 true,.conflict 16]⟩,
⟨144,.derived ⟨274877906952,2097184⟩ [.unit 119 86 false,.unit 135 4 true,.unit 143 22 false,.unit 81 6 true,.unit 14 70 false,.unit 137 18 true,.unit 18 37 false,.unit 13 69 false,.unit 4 1 false,.unit 79 36 true,.unit 35 19 true,.unit 7 2 false,.unit 16 35 false,.conflict 39]⟩
]
def entries9 : List (Entry 7) := [
⟨145,.derived ⟨274877906952,2097152⟩ [.unit 137 18 true,.unit 18 37 false,.unit 144 5 false,.unit 41 2 true,.unit 140 1 true,.conflict 1]⟩,
⟨146,.derived ⟨274877906944,2097152⟩ [.unit 137 18 true,.unit 135 4 true,.unit 18 37 false,.unit 143 22 false,.unit 81 6 true,.unit 14 70 false,.unit 145 3 true,.unit 10 52 false,.unit 12 54 false,.unit 142 5 false,.unit 41 2 true,.unit 7 36 false,.unit 6 35 false,.conflict 77]⟩,
⟨147,.derived ⟨412316860416,0⟩ [.unit 119 86 false,.unit 146 21 false,.unit 137 18 true,.unit 135 4 true,.unit 71 22 true,.unit 125 1 false,.unit 37 5 true,.unit 13 69 false,.unit 139 36 true,.unit 7 2 false,.unit 42 6 true,.unit 142 3 false,.unit 35 19 true,.unit 39 35 true,.conflict 16]⟩,
⟨148,.derived ⟨274877906952,32⟩ [.unit 119 86 false,.unit 147 37 true,.unit 146 21 false,.unit 137 18 true,.unit 135 4 true,.unit 13 69 false,.unit 8 2 false,.unit 42 6 true,.unit 39 35 true,.unit 14 70 false,.unit 16 19 false,.unit 35 1 true,.unit 5 22 false,.unit 3 20 false,.conflict 75]⟩,
⟨149,.derived ⟨274877906952,0⟩ [.unit 147 37 true,.unit 146 21 false,.unit 137 18 true,.unit 148 5 false,.unit 37 1 true,.unit 1 2 false,.unit 39 35 true,.unit 27 53 false,.unit 16 19 false,.conflict 48]⟩,
⟨150,.derived ⟨274877906944,2⟩ [.unit 135 4 true,.unit 149 3 true,.unit 10 52 false,.unit 137 18 true,.unit 1 2 false,.unit 125 22 false,.unit 3 20 false,.unit 2 19 false,.unit 42 6 true,.unit 14 70 false,.unit 12 54 false,.conflict 73]⟩,
⟨151,.derived ⟨274877906944,0⟩ [.unit 135 4 true,.unit 146 21 false,.unit 147 37 true,.unit 149 3 true,.unit 150 1 false,.unit 37 5 true,.unit 8 2 false,.unit 142 6 false,.conflict 42]⟩,
⟨152,.derived ⟨6,262184⟩ [.unit 151 38 true,.unit 19 22 false,.unit 38 6 true,.unit 142 4 false,.unit 40 36 true,.unit 36 20 true,.conflict 17]⟩,
⟨153,.derived ⟨84,262144⟩ [.unit 151 38 true,.unit 19 22 false,.unit 40 36 true,.unit 90 70 false,.unit 17 20 false,.conflict 52]⟩,
⟨154,.derived ⟨4,262184⟩ [.unit 151 38 true,.unit 11 53 false,.unit 19 22 false,.unit 152 1 true,.unit 123 6 false,.unit 153 4 true,.unit 13 69 false,.unit 99 21 true,.conflict 4]⟩,
⟨155,.derived ⟨0,58⟩ [.unit 4 21 false,.unit 11 53 false,.unit 13 69 false,.conflict 99]⟩,
⟨156,.derived ⟨4,40⟩ [.unit 151 38 true,.unit 119 86 false,.unit 11 53 false,.unit 154 18 false,.unit 34 1 true,.unit 4 21 false,.unit 2 19 false,.unit 45 37 true,.unit 43 35 true,.unit 28 54 false,.unit 155 4 false,.unit 40 36 true,.unit 30 70 false,.unit 29 69 false,.unit 26 52 false,.conflict 80]⟩,
⟨157,.derived ⟨262144,40⟩ [.unit 151 38 true,.unit 156 2 true,.unit 8 37 false,.unit 6 35 false,.unit 9 6 false,.unit 11 53 false,.unit 107 1 false,.unit 43 19 true,.unit 65 21 true,.unit 38 22 true,.unit 129 20 false,.unit 130 4 true,.unit 44 36 true,.conflict 7]⟩,
⟨158,.derived ⟨0,40⟩ [.unit 151 38 true,.unit 156 2 true,.unit 9 6 false,.unit 157 18 true,.unit 19 22 false,.unit 1 1 false,.conflict 38]⟩,
⟨159,.derived ⟨0,262148⟩ [.unit 151 38 true,.unit 9 6 false,.unit 19 22 false,.unit 1 1 false,.conflict 38]⟩,
⟨160,.derived ⟨0,12⟩ [.unit 151 38 true,.unit 9 6 false,.unit 6 35 false,.unit 159 18 false,.unit 107 1 false,.unit 43 19 true,.unit 128 21 true,.unit 38 22 true,.unit 129 20 false,.unit 130 4 true,.unit 44 36 true,.conflict 7]⟩
]
def entries10 : List (Entry 7) := [
⟨161,.derived ⟨262208,24⟩ [.unit 151 38 true,.unit 119 86 false,.unit 160 2 false,.unit 34 1 true,.unit 2 19 false,.unit 43 35 true,.unit 28 54 false,.unit 158 5 false,.unit 41 37 true,.unit 27 53 false,.unit 10 52 false,.unit 3 20 false,.unit 95 70 false,.unit 80 69 true,.unit 44 36 true,.conflict 29]⟩,
⟨162,.derived ⟨262208,8⟩ [.unit 151 38 true,.unit 119 86 false,.unit 158 5 false,.unit 160 2 false,.unit 41 37 true,.unit 161 4 false,.unit 40 36 true,.unit 30 70 false,.unit 29 69 false,.conflict 64]⟩,
⟨163,.derived ⟨1180591620717411303424,240518168576⟩ [.unit 151 38 true,.unit 119 86 false,.unit 28 54 false,.unit 27 53 false,.unit 29 69 false,.unit 26 52 false,.conflict 80]⟩,
⟨164,.derived ⟨262144,8⟩ [.unit 151 38 true,.unit 158 5 false,.unit 160 2 false,.unit 41 37 true,.unit 34 1 true,.unit 2 19 false,.unit 43 35 true,.unit 162 6 true,.unit 85 70 false,.unit 163 36 false,.unit 40 4 true,.unit 44 20 true,.conflict 3]⟩,
⟨165,.derived ⟨0,8⟩ [.unit 119 86 false,.unit 151 38 true,.unit 158 5 false,.unit 160 2 false,.unit 41 37 true,.unit 164 18 true,.unit 19 22 false,.unit 112 4 true,.unit 18 21 false,.unit 10 52 false,.unit 37 1 true,.unit 53 6 true,.unit 2 19 false,.unit 3 20 false,.unit 85 70 false,.unit 12 54 false,.conflict 73]⟩,
⟨166,.derived ⟨0,137439215616⟩ [.unit 151 38 true,.unit 165 3 false,.unit 119 86 false,.unit 159 2 false,.unit 39 35 true,.unit 16 19 false,.unit 28 54 false,.unit 19 22 false,.unit 18 21 false,.unit 27 53 false,.conflict 74]⟩,
⟨167,.derived ⟨0,262160⟩ [.unit 151 38 true,.unit 165 3 false,.unit 119 86 false,.unit 159 2 false,.unit 39 35 true,.unit 16 19 false,.unit 35 1 true,.unit 166 37 false,.unit 41 5 true,.unit 4 21 false,.unit 19 22 false,.unit 28 54 false,.unit 50 6 true,.unit 85 70 false,.unit 3 20 false,.unit 13 69 false,.conflict 75]⟩,
⟨168,.derived ⟨0,262144⟩ [.unit 165 3 false,.unit 159 2 false,.unit 39 35 true,.unit 16 19 false,.unit 167 4 false,.unit 40 36 true,.unit 17 20 false,.unit 26 52 false,.conflict 47]⟩,
⟨169,.derived ⟨6291456,4⟩ [.unit 168 18 false,.unit 151 38 true,.unit 119 86 false,.unit 45 37 true,.unit 9 6 false,.unit 8 5 false,.conflict 53]⟩,
⟨170,.derived ⟨0,240518168576⟩ [.unit 151 38 true,.unit 163 70 true,.conflict 30]⟩,
⟨171,.derived ⟨6291456,0⟩ [.unit 165 3 false,.unit 168 18 false,.unit 45 37 true,.unit 128 1 true,.unit 169 2 false,.unit 39 35 true,.unit 170 36 false,.unit 40 4 true,.unit 44 20 true,.conflict 3]⟩,
⟨172,.derived ⟨68719476740,0⟩ [.unit 168 18 false,.unit 44 20 true,.unit 34 1 true,.unit 40 4 true,.conflict 3]⟩,
⟨173,.derived ⟨0,171798691844⟩ [.unit 151 38 true,.unit 119 86 false,.unit 165 3 false,.unit 8 5 false,.unit 9 6 false,.unit 28 54 false,.unit 27 53 false,.conflict 63]⟩,
⟨174,.derived ⟨68723671040,137438953472⟩ [.unit 151 38 true,.unit 168 18 false,.unit 165 3 false,.unit 44 20 true,.unit 172 2 true,.unit 9 6 false,.unit 38 1 true,.unit 3 4 false,.unit 173 35 false,.unit 43 19 true,.unit 54 52 true,.conflict 20]⟩,
⟨175,.derived ⟨4194304,137438953472⟩ [.unit 119 86 false,.unit 151 38 true,.unit 165 3 false,.unit 174 36 true,.unit 30 70 false,.unit 29 69 false,.unit 170 35 false,.unit 39 2 true,.unit 9 6 false,.unit 8 5 false,.unit 7 4 false,.conflict 64]⟩,
⟨176,.derived ⟨4194304,68719476740⟩ [.unit 151 38 true,.unit 119 86 false,.unit 30 70 false,.unit 171 21 true,.unit 9 6 false,.unit 7 4 false,.unit 38 1 true,.unit 52 20 true,.unit 4 5 false,.unit 23 69 false,.conflict 64]⟩
]
def entries11 : List (Entry 7) := [
⟨177,.derived ⟨4194308,0⟩ [.unit 168 18 false,.unit 175 37 false,.unit 171 21 true,.unit 34 1 true,.unit 41 5 true,.conflict 4]⟩,
⟨178,.derived ⟨4194304,0⟩ [.unit 151 38 true,.unit 168 18 false,.unit 171 21 true,.unit 175 37 false,.unit 177 2 true,.unit 9 6 false,.unit 176 36 false,.unit 38 1 true,.unit 44 20 true,.unit 4 5 false,.unit 3 4 false,.unit 23 69 false,.conflict 59]⟩,
⟨179,.derived ⟨68719476752,0⟩ [.unit 178 22 true,.unit 168 18 false,.unit 165 3 false,.unit 172 2 true,.unit 44 20 true,.unit 133 21 false,.unit 45 37 true,.unit 173 35 false,.unit 43 19 true,.unit 54 52 true,.conflict 20]⟩,
⟨180,.derived ⟨0,1048592⟩ [.unit 178 22 true,.unit 165 3 false,.unit 168 18 false,.unit 3 1 false,.unit 128 21 true,.unit 35 19 true,.conflict 129]⟩,
⟨181,.derived ⟨68719476736,0⟩ [.unit 168 18 false,.unit 44 20 true,.unit 179 4 true,.conflict 180]⟩,
⟨182,.derived ⟨0,1180591620717411303424⟩ [.unit 181 36 true,.unit 151 38 true,.conflict 30]⟩,
⟨183,.derived ⟨2,0⟩ [.unit 178 22 true,.unit 168 18 false,.unit 181 36 true,.unit 34 2 true,.unit 130 4 true,.conflict 7]⟩,
⟨184,.derived ⟨0,64⟩ [.unit 183 1 true,.unit 178 22 true,.conflict 5]⟩,
⟨185,.derived ⟨0,2097152⟩ [.unit 168 18 false,.unit 178 22 true,.unit 183 1 true,.unit 165 3 false,.unit 181 36 true,.unit 133 4 true,.unit 4 5 false,.unit 7 2 false,.unit 39 35 true,.unit 41 37 true,.conflict 170]⟩,
⟨186,.derived ⟨137438953472,0⟩ [.unit 185 21 false,.unit 168 18 false,.conflict 45]⟩,
⟨187,.derived ⟨0,590295810358705651712⟩ [.unit 186 37 true,.unit 181 36 true,.conflict 29]⟩,
⟨188,.derived ⟨0,34359738368⟩ [.unit 186 37 true,.unit 181 36 true,.conflict 170]⟩,
⟨189,.derived ⟨4,0⟩ [.unit 188 35 false,.unit 165 3 false,.conflict 39]⟩,
⟨190,.derived ⟨0,16⟩ [.unit 189 2 true,.unit 181 36 true,.conflict 7]⟩,
⟨191,.derived ⟨0,32⟩ [.unit 189 2 true,.unit 186 37 true,.conflict 8]⟩,
⟨192,.derived ⟨0,0⟩ [.unit 190 4 false,.unit 191 5 false,.unit 184 6 false,.unit 187 69 false,.unit 182 70 false,.unit 119 86 false,.conflict 64]⟩
]
def tree : Tree 7 := (.split 97 (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 65 (.bucket entries3) (.split 81 (.bucket entries4) (.bucket entries5)))) (.split 145 (.split 113 (.bucket entries6) (.split 129 (.bucket entries7) (.bucket entries8))) (.split 161 (.bucket entries9) (.split 177 (.bucket entries10) (.bucket entries11)))))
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
end UniformD9FiveH58Seed00
end Erdos23SwitchSat
