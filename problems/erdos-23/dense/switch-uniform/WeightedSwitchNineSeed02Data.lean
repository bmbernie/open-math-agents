import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace NineReducedH57Seed04
def weights : List ℕ := [6,2,2,2,2,2,2,1]
def gain (i : Fin 8) : ℕ := weights.get i
def entries0 : List (ProofEntry 8) := [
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
def entries1 : List (ProofEntry 8) := [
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
def entries2 : List (ProofEntry 8) := [
⟨33,.initial (.triangle 1 4 7)⟩,
⟨34,.initial (.triangle 1 5 6)⟩,
⟨35,.initial (.triangle 1 5 7)⟩,
⟨36,.initial (.triangle 1 6 7)⟩,
⟨37,.initial (.triangle 2 3 4)⟩,
⟨38,.initial (.triangle 2 3 5)⟩,
⟨39,.initial (.triangle 2 3 6)⟩,
⟨40,.initial (.triangle 2 3 7)⟩,
⟨41,.initial (.triangle 2 4 5)⟩,
⟨42,.initial (.triangle 2 4 6)⟩,
⟨43,.initial (.triangle 2 4 7)⟩,
⟨44,.initial (.triangle 2 5 6)⟩,
⟨45,.initial (.triangle 2 5 7)⟩,
⟨46,.initial (.triangle 2 6 7)⟩,
⟨47,.initial (.triangle 3 4 5)⟩,
⟨48,.initial (.triangle 3 4 6)⟩
]
def entries3 : List (ProofEntry 8) := [
⟨49,.initial (.triangle 3 4 7)⟩,
⟨50,.initial (.triangle 3 5 6)⟩,
⟨51,.initial (.triangle 3 5 7)⟩,
⟨52,.initial (.triangle 3 6 7)⟩,
⟨53,.initial (.triangle 4 5 6)⟩,
⟨54,.initial (.triangle 4 5 7)⟩,
⟨55,.initial (.triangle 4 6 7)⟩,
⟨56,.initial (.triangle 5 6 7)⟩,
⟨57,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨58,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨59,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨60,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨61,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨62,.initial (.switch [0,1,7] [(0,1),(0,7),(1,7)])⟩,
⟨63,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨64,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩
]
def entries4 : List (ProofEntry 8) := [
⟨65,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨66,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨67,.initial (.switch [0,2,7] [(0,2),(0,7),(2,7)])⟩,
⟨68,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨69,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨70,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨71,.initial (.switch [0,3,7] [(0,3),(0,7),(3,7)])⟩,
⟨72,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨73,.initial (.switch [0,4,6] [(0,4),(0,6),(4,6)])⟩,
⟨74,.initial (.switch [0,4,7] [(0,4),(0,7),(4,7)])⟩,
⟨75,.initial (.switch [0,5,6] [(0,5),(0,6),(5,6)])⟩,
⟨76,.initial (.switch [0,5,7] [(0,5),(0,7),(5,7)])⟩,
⟨77,.initial (.switch [0,6,7] [(0,6),(0,7),(6,7)])⟩,
⟨78,.initial (.switch [0,2,3,7] [(0,2),(0,7),(2,3),(2,7),(3,7)])⟩,
⟨79,.initial (.switch [0,3,4,5] [(0,3),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨80,.initial (.switch [0,3,4,5] [(0,4),(0,5),(3,4),(3,5),(4,5)])⟩
]
def entries5 : List (ProofEntry 8) := [
⟨81,.initial (.switch [0,3,4,6] [(0,3),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨82,.initial (.switch [0,3,4,6] [(0,4),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨83,.initial (.switch [0,3,5,6] [(0,3),(0,6),(3,5),(3,6),(5,6)])⟩,
⟨84,.initial (.switch [0,3,5,7] [(0,3),(0,5),(3,5),(3,7),(5,7)])⟩,
⟨85,.initial (.switch [0,4,5,6] [(0,4),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨86,.initial (.switch [1,2,3,4,5] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨87,.initial (.switch [1,2,3,4,6] [(1,2),(1,3),(1,4),(1,6),(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)])⟩,
⟨88,.initial (.switch [1,2,3,4,7] [(1,2),(1,3),(1,4),(1,7),(2,3),(2,4),(2,7),(3,4),(3,7),(4,7)])⟩,
⟨89,.initial (.switch [1,2,3,5,6] [(1,2),(1,3),(1,5),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)])⟩,
⟨90,.initial (.switch [1,2,3,5,7] [(1,2),(1,3),(1,5),(1,7),(2,3),(2,5),(2,7),(3,5),(3,7),(5,7)])⟩,
⟨91,.initial (.switch [1,2,3,6,7] [(1,2),(1,3),(1,6),(1,7),(2,3),(2,6),(2,7),(3,6),(3,7),(6,7)])⟩,
⟨92,.initial (.switch [1,2,4,5,6] [(1,2),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨93,.initial (.switch [1,2,4,5,7] [(1,2),(1,4),(1,5),(1,7),(2,4),(2,5),(2,7),(4,5),(4,7),(5,7)])⟩,
⟨94,.initial (.switch [1,2,4,6,7] [(1,2),(1,4),(1,6),(1,7),(2,4),(2,6),(2,7),(4,6),(4,7),(6,7)])⟩,
⟨95,.initial (.switch [1,2,5,6,7] [(1,2),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(5,6),(5,7),(6,7)])⟩,
⟨96,.initial (.switch [1,3,4,5,6] [(1,3),(1,4),(1,5),(1,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩
]
def entries6 : List (ProofEntry 8) := [
⟨97,.initial (.switch [1,3,4,5,7] [(1,3),(1,4),(1,5),(1,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨98,.initial (.switch [1,3,4,6,7] [(1,3),(1,4),(1,6),(1,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨99,.initial (.switch [1,3,5,6,7] [(1,3),(1,5),(1,6),(1,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨100,.initial (.switch [1,4,5,6,7] [(1,4),(1,5),(1,6),(1,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨101,.initial (.switch [2,3,4,5,6] [(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨102,.initial (.switch [2,3,4,5,7] [(2,3),(2,4),(2,5),(2,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨103,.initial (.switch [2,3,4,6,7] [(2,3),(2,4),(2,6),(2,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨104,.initial (.switch [2,3,5,6,7] [(2,3),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨105,.initial (.switch [2,4,5,6,7] [(2,4),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨106,.initial (.switch [3,4,5,6,7] [(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨107,.derived [((2,7),false),((3,7),false),((4,7),false),((5,7),false),((6,7),false)] [52,51,49,55,54,56,40,43,45,46,101]⟩,
⟨108,.derived [((1,7),false),((3,7),false),((4,7),false),((5,7),false),((6,7),false)] [52,51,49,55,54,56,30,33,35,36,96]⟩,
⟨109,.derived [((1,4),true),((1,5),true),((1,6),true),((2,4),true),((2,5),true),((2,6),true),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [101,96,92,22]⟩,
⟨110,.derived [((0,7),false),((3,7),false),((4,7),false)] [49,15,18,68]⟩,
⟨111,.derived [((2,4),true),((2,5),true),((2,6),true),((0,2),false),((0,1),false),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [1,101,7,68,79,81,3,4,92,5]⟩,
⟨112,.derived [((2,5),true),((2,6),true),((0,2),false),((0,1),false),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [1,111,8,68,80,82,2,7,4,5,89]⟩
]
def entries7 : List (ProofEntry 8) := [
⟨113,.derived [((2,6),true),((0,2),false),((0,1),false),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [1,112,9,69,72,75,2,7,3,8,5,87]⟩,
⟨114,.derived [((3,7),false),((4,7),false),((5,7),false),((6,7),false)] [55,54,56,49,51,52,107,108,110,62,67,1,113,10,70,73,75,2,7,3,8,4,9,86]⟩,
⟨115,.derived [((0,1),false),((1,2),true),((2,5),true),((0,5),false),((2,4),true),((2,3),true),((3,5),true),((0,4),false),((0,3),false),((3,4),true),((4,5),true)] [2,3,4,86]⟩,
⟨116,.derived [((0,1),true),((0,6),true),((0,7),true),((6,7),false)] [62,61,36]⟩,
⟨117,.derived [((2,6),false),((3,5),true),((0,4),false),((0,3),false),((0,7),true),((3,4),true),((4,5),true),((5,6),true),((6,7),false)] [46,67,7,8,10,75,9,116,1,115]⟩,
⟨118,.derived [((0,1),false),((0,5),false),((0,6),false),((2,4),true),((2,5),true),((2,6),true),((3,5),true),((3,6),true),((0,4),false),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [3,4,5,109]⟩,
⟨119,.derived [((2,4),true),((2,5),true),((2,6),true),((3,5),true),((3,6),true),((0,4),false),((0,3),false),((0,7),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [101,7,67,66,65,118,57,62,26]⟩,
⟨120,.derived [((2,4),false),((0,4),false),((0,7),true),((4,7),false)] [43,8,67]⟩,
⟨121,.derived [((3,5),true),((3,6),true),((0,4),false),((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [120,114,71,55,54,56,117,119,45,67,113,9,62,60,35]⟩,
⟨122,.derived [((0,1),true),((0,5),true),((0,7),true),((5,7),false)] [62,60,35]⟩,
⟨123,.derived [((2,5),false),((1,4),true),((0,6),false),((3,5),false),((3,6),true),((2,4),true),((0,7),true),((3,4),true),((3,7),true),((4,6),true),((5,7),false)] [71,13,122,5,2,38,45,78,10,1,87]⟩,
⟨124,.derived [((3,6),true),((0,4),false),((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [120,114,71,55,56,121,13,75,122,2,3,5,123,65,7,10,1,87]⟩,
⟨125,.derived [((0,4),false),((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [114,71,54,56,120,124,14,75,116,13,2,3,4,117,66,7,9,1,86]⟩,
⟨126,.derived [((0,2),false),((0,1),false),((3,6),true),((3,5),true),((0,6),false),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [10,113]⟩,
⟨127,.derived [((0,2),true),((0,4),true),((0,7),true),((4,7),false)] [67,64,43]⟩,
⟨128,.derived [((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [114,55,54,56,71,125,72,85,13,14,127,126,59,62,33]⟩
]
def entries8 : List (ProofEntry 8) := [
⟨129,.derived [((0,7),false),((4,7),false),((5,7),false)] [54,18,20,72]⟩,
⟨130,.derived [((0,1),true),((0,4),true),((0,7),true),((4,7),false)] [59,62,33]⟩,
⟨131,.derived [((4,7),false),((5,7),false),((6,7),false)] [56,54,55,114,129,71,128,12,72,85,127,13,14,7,10,9,130,2,4,5,1,89]⟩,
⟨132,.derived [((0,7),false),((5,7),false),((6,7),false)] [56,20,21,75]⟩,
⟨133,.derived [((0,2),false),((0,1),false),((0,6),false),((0,5),false),((0,4),false),((5,6),true)] [5,4,3,17,16,8,10,9,1,92]⟩,
⟨134,.derived [((0,2),true),((0,3),true),((0,7),true)] [71,63,67,40]⟩,
⟨135,.derived [((0,3),true),((5,7),false),((6,7),false)] [131,132,74,56,71,51,52,69,83,134,133,58,62,30]⟩,
⟨136,.derived [((0,2),false),((0,6),false),((2,6),true),((0,5),false),((0,3),false),((0,4),false),((5,6),true)] [17,14,16,13,12,7,8,9,101]⟩,
⟨137,.derived [((0,1),true),((0,2),true),((0,7),true)] [67,62,57,26]⟩,
⟨138,.derived [((0,6),false),((2,6),true),((0,5),false),((0,3),false),((0,4),false),((0,7),true),((5,6),true)] [16,13,12,14,17,136,137,2,3,4,5,96]⟩,
⟨139,.derived [((0,5),false),((5,7),false),((6,7),false)] [131,132,74,135,12,56,13,16,117,138,116,66,2,3,4,1,7,8,9,86]⟩,
⟨140,.derived [((0,2),false),((0,1),false),((0,6),false),((0,3),false),((0,4),false)] [5,3,2,17,14,12,7,8,10,1,87]⟩,
⟨141,.derived [((5,7),false),((6,7),false)] [56,131,132,74,135,139,75,122,140,67,65,45]⟩,
⟨142,.derived [((0,3),false),((0,6),false),((5,6),true),((0,7),true),((0,4),false),((6,7),false)] [141,76,16,12,13,138,117]⟩,
⟨143,.derived [((0,6),false),((5,6),true),((0,7),true),((0,4),false),((6,7),false)] [141,76,142,71,134,133,58,62,30]⟩,
⟨144,.derived [((0,3),true),((0,6),true),((0,7),true),((6,7),false)] [71,70,52]⟩
]
def entries9 : List (ProofEntry 8) := [
⟨145,.derived [((5,6),true),((0,7),true),((0,4),false),((6,7),false)] [141,76,16,143,116,144,12,13,117,66,7,8,9,1,115]⟩,
⟨146,.derived [((0,2),false),((0,3),false),((0,1),false),((0,5),false),((0,4),false)] [13,12,16,7,8,9,1,115]⟩,
⟨147,.derived [((0,7),true),((0,4),false),((6,7),false)] [141,76,145,19,116,144,146,67,66,46]⟩,
⟨148,.derived [((0,1),false),((0,5),false),((0,3),false),((0,7),false),((0,4),false),((5,7),true)] [13,16,15,12,18,6,3,4,2,97]⟩,
⟨149,.derived [((0,2),true),((0,1),true),((0,6),true)] [61,66,57,25]⟩,
⟨150,.derived [((0,5),false),((0,3),false),((0,6),true),((0,7),false),((0,4),false),((5,7),true)] [15,12,18,16,13,148,149,11,7,8,9,102]⟩,
⟨151,.derived [((0,1),true),((0,5),true),((0,6),true)] [75,60,61,34]⟩,
⟨152,.derived [((0,2),false),((0,1),false),((0,3),false),((0,7),false),((0,4),false)] [2,3,6,15,12,18,11,7,8,1,88]⟩,
⟨153,.derived [((0,3),false),((0,6),true),((5,7),true),((0,7),false),((0,4),false)] [150,75,151,152,66,65,44]⟩,
⟨154,.derived [((0,5),true),((3,7),true),((0,3),true),((0,6),true),((5,7),true)] [70,75,84,50]⟩,
⟨155,.derived [((0,2),true),((0,3),true),((0,6),true)] [70,63,66,39]⟩,
⟨156,.derived [((0,1),false),((0,2),false),((0,5),false),((0,7),false),((0,4),false),((5,7),true)] [9,8,11,16,18,6,3,4,1,93]⟩,
⟨157,.derived [((0,4),false),((6,7),false)] [141,147,21,153,70,52,154,155,156,58,61,29]⟩,
⟨158,.derived [((0,3),true),((0,6),true),((0,4),true)] [73,68,70,48]⟩,
⟨159,.derived [((0,1),true),((0,6),true),((0,4),true)] [73,59,61,32]⟩,
⟨160,.derived [((0,5),false),((2,7),true),((0,2),false),((1,7),true),((0,1),false),((3,7),true),((0,3),false),((5,7),true)] [1,7,2,13,9,4,90]⟩
]
def entries10 : List (ProofEntry 8) := [
⟨161,.derived [((0,5),true),((0,6),true),((0,4),true)] [73,72,75,53]⟩,
⟨162,.derived [((0,2),false),((0,5),false),((0,1),false),((0,3),false),((0,7),false),((5,7),true)] [6,15,11,160]⟩,
⟨163,.derived [((0,7),false),((6,7),false)] [157,141,21,73,158,159,161,162,66,64,42]⟩,
⟨164,.derived [((0,3),false),((6,7),false)] [157,163,74,130,55,73,5,127,10,141,76,19,4,9,1,14,13,7,2,89]⟩,
⟨165,.derived [((6,7),false)] [157,163,74,164,68,71,49]⟩,
⟨166,.derived [((0,7),true),((0,4),true),((0,3),true)] [68,74,71,49]⟩,
⟨167,.derived [((0,5),false),((0,2),false),((0,3),true),((0,1),false),((0,6),false)] [165,10,1,5,19,4,9,133,166,20,6,11,95]⟩,
⟨168,.derived [((0,4),true),((0,5),true),((0,3),true)] [69,68,72,47]⟩,
⟨169,.derived [((0,7),false),((4,6),true),((0,4),false),((2,6),true),((0,2),false),((1,6),true),((0,1),false)] [165,8,3,1,18,6,11,94]⟩,
⟨170,.derived [((0,2),false),((0,3),true),((0,1),false),((0,6),false)] [5,10,167,69,168,17,169,76,71,51]⟩,
⟨171,.derived [((0,5),true),((0,2),true),((0,3),true)] [63,69,65,38]⟩,
⟨172,.derived [((0,4),false),((0,3),true),((0,1),false),((0,6),false)] [165,170,134,171,20,4,19,6,5,17,3,16,18,100]⟩,
⟨173,.derived [((0,3),true),((0,1),false),((0,6),false)] [170,63,172,68,64,37]⟩,
⟨174,.derived [((0,7),false),((5,6),true),((0,5),false),((3,6),true),((0,3),false),((1,6),true),((0,1),false)] [165,13,4,2,6,15,20,99]⟩,
⟨175,.derived [((0,7),true),((0,2),true),((0,4),true)] [74,127]⟩,
⟨176,.derived [((0,5),false),((0,7),false),((0,1),false),((0,6),false)] [173,14,5,19,174]⟩
]
def entries11 : List (ProofEntry 8) := [
⟨177,.derived [((0,2),true),((0,4),true),((0,1),false),((0,6),false)] [64,175,176,65,72,41]⟩,
⟨178,.derived [((0,7),false),((2,6),true),((0,2),false),((3,6),true),((0,3),false),((1,6),true),((0,1),false)] [165,7,1,2,6,11,15,91]⟩,
⟨179,.derived [((0,5),true),((0,7),true),((0,4),true)] [74,72,76,54]⟩,
⟨180,.derived [((0,4),true),((0,1),false),((0,6),false)] [173,2,14,5,177,1,10,7,178,179,19,4,9,13,89]⟩,
⟨181,.derived [((0,5),true),((0,7),true),((0,2),true)] [67,65,76,45]⟩,
⟨182,.derived [((0,5),false),((0,1),false),((0,6),false)] [173,180,12,3,17,2,14,5,19,4,13,16,96]⟩,
⟨183,.derived [((0,1),false),((0,6),false)] [165,5,173,14,2,180,17,140,3,12,182,181,6,15,18,98]⟩,
⟨184,.derived [((0,2),true),((0,5),true),((0,1),true)] [60,57,65,24]⟩,
⟨185,.derived [((0,2),false),((0,3),false),((0,4),false),((0,7),false),((0,6),false)] [165,12,15,14,18,17,10,7,11,8,103]⟩,
⟨186,.derived [((0,3),false),((0,4),false),((0,7),false),((0,6),false)] [165,18,17,183,14,15,12,185,184,19,13,20,16,106]⟩,
⟨187,.derived [((0,2),true),((0,3),true),((0,1),true)] [58,63,57,22]⟩,
⟨188,.derived [((0,5),false),((0,4),false),((0,7),false),((0,6),false)] [165,183,186,187,8,11,10,18,17,19,20,16,9,105]⟩,
⟨189,.derived [((0,4),false),((0,7),false),((0,6),false)] [183,186,58,188,69,60,28]⟩,
⟨190,.derived [((0,5),true),((0,4),true),((0,1),true)] [59,72,60,31]⟩,
⟨191,.derived [((0,2),false),((0,3),false),((0,7),false),((0,6),false)] [165,183,189,190,13,15,14,20,19,10,7,11,9,104]⟩,
⟨192,.derived [((0,2),true),((0,4),true),((0,1),true)] [59,57,64,23]⟩
]
def entries12 : List (ProofEntry 8) := [
⟨193,.derived [((0,7),false),((0,6),false)] [183,189,59,192,191,58,68,27]⟩,
⟨194,.derived [((0,3),true),((0,6),false)] [183,193,62,58,71,30]⟩,
⟨195,.derived [((0,5),false),((0,4),false),((0,6),false)] [194,183,193,137,10,19,138]⟩,
⟨196,.derived [((0,5),true),((0,7),true),((0,1),true)] [122,76]⟩,
⟨197,.derived [((0,4),true),((0,7),true),((0,1),true)] [130,74]⟩,
⟨198,.derived [((0,6),false)] [183,193,196,195,197]⟩,
⟨199,.derived [((0,7),true)] [198,165,77]⟩,
⟨200,.derived [((0,1),true)] [199,198,61,151,159,20,153,70,58,29]⟩,
⟨201,.derived [((5,7),true),((0,5),false),((0,4),false)] [198,199,200,148,156,155]⟩,
⟨202,.derived [((0,5),false),((0,4),false)] [199,20,201]⟩,
⟨203,.derived [((0,3),true),((0,5),true)] [198,75,70,69,50]⟩,
⟨204,.derived [((0,4),false)] [200,199,198,202,75,203,152,66,65,44]⟩,
⟨205,.derived [((4,6),true)] [204,198,73]⟩,
⟨206,.derived [((0,3),true)] [204,198,158]⟩,
⟨207,.derived [((0,5),true)] [204,198,161]⟩,
⟨208,.derived [((5,7),false)] [207,199,20]⟩
]
def entries13 : List (ProofEntry 8) := [
⟨209,.derived [((0,2),false)] [208,200,199,206,207,162]⟩,
⟨210,.derived [((2,6),true)] [209,198,66]⟩,
⟨211,.derived [((2,4),true)] [209,204,64]⟩,
⟨212,.derived [] [211,210,205,42]⟩
]
def tree : ProofTree 8 := (.split 113 (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 81 (.split 65 (.bucket entries3) (.bucket entries4)) (.split 97 (.bucket entries5) (.bucket entries6)))) (.split 161 (.split 129 (.bucket entries7) (.split 145 (.bucket entries8) (.bucket entries9))) (.split 193 (.split 177 (.bucket entries10) (.bucket entries11)) (.split 209 (.bucket entries12) (.bucket entries13)))))
end NineReducedH57Seed04
end Erdos23SwitchSat
