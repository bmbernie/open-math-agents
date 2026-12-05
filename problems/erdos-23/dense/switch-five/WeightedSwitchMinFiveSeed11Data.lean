import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace Min5ReducedH61Seed11
def weights : List ℕ := [3,1,1,1,1,1,1,1]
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
⟨78,.initial (.switch [1,2,3,4,5] [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨79,.initial (.switch [1,2,3,4,6] [(1,2),(1,3),(1,4),(1,6),(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)])⟩,
⟨80,.initial (.switch [1,2,3,4,7] [(1,2),(1,3),(1,4),(1,7),(2,3),(2,4),(2,7),(3,4),(3,7),(4,7)])⟩
]
def entries5 : List (ProofEntry 8) := [
⟨81,.initial (.switch [1,2,3,5,6] [(1,2),(1,3),(1,5),(1,6),(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)])⟩,
⟨82,.initial (.switch [1,2,3,5,7] [(1,2),(1,3),(1,5),(1,7),(2,3),(2,5),(2,7),(3,5),(3,7),(5,7)])⟩,
⟨83,.initial (.switch [1,2,3,6,7] [(1,2),(1,3),(1,6),(1,7),(2,3),(2,6),(2,7),(3,6),(3,7),(6,7)])⟩,
⟨84,.initial (.switch [1,2,4,5,6] [(1,2),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨85,.initial (.switch [1,2,4,5,7] [(1,2),(1,4),(1,5),(1,7),(2,4),(2,5),(2,7),(4,5),(4,7),(5,7)])⟩,
⟨86,.initial (.switch [1,2,4,6,7] [(1,2),(1,4),(1,6),(1,7),(2,4),(2,6),(2,7),(4,6),(4,7),(6,7)])⟩,
⟨87,.initial (.switch [1,2,5,6,7] [(1,2),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),(5,6),(5,7),(6,7)])⟩,
⟨88,.initial (.switch [1,3,4,5,6] [(1,3),(1,4),(1,5),(1,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨89,.initial (.switch [1,3,4,5,7] [(1,3),(1,4),(1,5),(1,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨90,.initial (.switch [1,3,4,6,7] [(1,3),(1,4),(1,6),(1,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨91,.initial (.switch [1,3,5,6,7] [(1,3),(1,5),(1,6),(1,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩,
⟨92,.initial (.switch [1,4,5,6,7] [(1,4),(1,5),(1,6),(1,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨93,.initial (.switch [2,3,4,5,6] [(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨94,.initial (.switch [2,3,4,5,7] [(2,3),(2,4),(2,5),(2,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨95,.initial (.switch [2,3,4,6,7] [(2,3),(2,4),(2,6),(2,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨96,.initial (.switch [2,3,5,6,7] [(2,3),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(5,6),(5,7),(6,7)])⟩
]
def entries6 : List (ProofEntry 8) := [
⟨97,.initial (.switch [2,4,5,6,7] [(2,4),(2,5),(2,6),(2,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨98,.initial (.switch [3,4,5,6,7] [(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)])⟩,
⟨99,.derived [((2,7),false),((3,7),false),((4,7),false),((5,7),false),((6,7),false)] [52,51,49,55,54,56,40,43,45,46,93]⟩,
⟨100,.derived [((1,7),false),((3,7),false),((4,7),false),((5,7),false),((6,7),false)] [52,51,49,55,54,56,30,33,35,36,88]⟩,
⟨101,.derived [((1,4),true),((1,5),true),((1,6),true),((2,4),true),((2,5),true),((2,6),true),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [93,88,84,22]⟩,
⟨102,.derived [((0,7),false),((3,7),false),((4,7),false)] [49,15,18,68]⟩,
⟨103,.derived [((2,4),true),((2,5),true),((2,6),true),((0,2),false),((0,1),false),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [1,93,7,68,69,70,3,4,84,5]⟩,
⟨104,.derived [((2,5),true),((2,6),true),((0,2),false),((0,1),false),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [1,103,8,68,72,73,2,7,4,5,81]⟩,
⟨105,.derived [((2,6),true),((0,2),false),((0,1),false),((3,6),true),((3,5),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [1,104,9,69,72,75,2,7,3,8,5,79]⟩,
⟨106,.derived [((3,7),false),((4,7),false),((5,7),false),((6,7),false)] [55,54,56,49,51,52,99,100,102,62,67,1,105,10,70,73,75,2,7,3,8,4,9,78]⟩,
⟨107,.derived [((0,1),false),((1,2),true),((2,5),true),((0,5),false),((2,4),true),((2,3),true),((3,5),true),((0,4),false),((0,3),false),((3,4),true),((4,5),true)] [2,3,4,78]⟩,
⟨108,.derived [((0,1),true),((0,6),true),((0,7),true),((6,7),false)] [62,61,36]⟩,
⟨109,.derived [((2,6),false),((3,5),true),((0,4),false),((0,3),false),((0,7),true),((3,4),true),((4,5),true),((5,6),true),((6,7),false)] [46,67,7,8,10,75,9,108,1,107]⟩,
⟨110,.derived [((0,1),false),((0,5),false),((0,6),false),((2,4),true),((2,5),true),((2,6),true),((3,5),true),((3,6),true),((0,4),false),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [3,4,5,101]⟩,
⟨111,.derived [((2,4),true),((2,5),true),((2,6),true),((3,5),true),((3,6),true),((0,4),false),((0,3),false),((0,7),true),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [93,7,67,66,65,110,57,62,26]⟩,
⟨112,.derived [((2,4),false),((0,4),false),((0,7),true),((4,7),false)] [43,8,67]⟩
]
def entries7 : List (ProofEntry 8) := [
⟨113,.derived [((3,5),true),((3,6),true),((0,4),false),((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [112,106,71,55,54,56,109,111,45,67,105,9,62,60,35]⟩,
⟨114,.derived [((0,1),true),((0,5),true),((0,7),true),((5,7),false)] [62,60,35]⟩,
⟨115,.derived [((2,5),false),((1,4),true),((1,3),true),((0,1),false),((0,6),false),((3,5),false),((3,6),true),((2,4),true),((0,7),true),((3,4),true),((4,6),true),((5,7),false)] [5,38,45,67,10,1,79]⟩,
⟨116,.derived [((3,6),true),((0,4),false),((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [112,106,71,55,56,113,13,75,114,2,3,5,115,65,7,10,1,79]⟩,
⟨117,.derived [((0,4),false),((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [106,71,54,56,112,116,14,75,108,13,2,3,4,109,66,7,9,1,78]⟩,
⟨118,.derived [((0,2),false),((0,1),false),((3,6),true),((3,5),true),((0,6),false),((3,4),true),((4,6),true),((4,5),true),((5,6),true)] [10,105]⟩,
⟨119,.derived [((0,2),true),((0,4),true),((0,7),true),((4,7),false)] [67,64,43]⟩,
⟨120,.derived [((0,7),true),((3,4),true),((4,7),false),((5,7),false),((6,7),false)] [106,55,54,56,71,117,72,73,13,14,119,118,59,62,33]⟩,
⟨121,.derived [((0,7),false),((4,7),false),((5,7),false)] [54,18,20,72]⟩,
⟨122,.derived [((0,1),true),((0,4),true),((0,7),true),((4,7),false)] [59,62,33]⟩,
⟨123,.derived [((4,7),false),((5,7),false),((6,7),false)] [56,54,55,106,121,71,120,12,72,73,119,13,14,7,10,9,122,2,4,5,1,81]⟩,
⟨124,.derived [((0,7),false),((5,7),false),((6,7),false)] [56,20,21,75]⟩,
⟨125,.derived [((0,2),false),((0,1),false),((0,6),false),((0,5),false),((0,4),false),((5,6),true)] [5,4,3,17,16,8,10,9,1,84]⟩,
⟨126,.derived [((0,2),true),((0,3),true),((0,7),true)] [71,63,67,40]⟩,
⟨127,.derived [((0,3),true),((5,7),false),((6,7),false)] [123,124,74,56,71,51,52,69,70,126,125,58,62,30]⟩,
⟨128,.derived [((0,2),false),((0,6),false),((2,6),true),((0,5),false),((0,3),false),((0,4),false),((5,6),true)] [17,14,16,13,12,7,8,9,93]⟩
]
def entries8 : List (ProofEntry 8) := [
⟨129,.derived [((0,1),true),((0,2),true),((0,7),true)] [67,62,57,26]⟩,
⟨130,.derived [((0,6),false),((2,6),true),((0,5),false),((0,3),false),((0,4),false),((0,7),true),((5,6),true)] [16,13,12,14,17,128,129,2,3,4,5,88]⟩,
⟨131,.derived [((0,5),false),((5,7),false),((6,7),false)] [123,124,74,127,12,56,13,16,109,130,108,66,2,3,4,1,7,8,9,78]⟩,
⟨132,.derived [((0,2),false),((0,1),false),((0,6),false),((0,3),false),((0,4),false)] [5,3,2,17,14,12,7,8,10,1,79]⟩,
⟨133,.derived [((5,7),false),((6,7),false)] [56,123,124,74,127,131,75,114,132,67,65,45]⟩,
⟨134,.derived [((0,3),false),((0,6),false),((5,6),true),((0,7),true),((0,4),false),((6,7),false)] [133,76,16,12,13,130,109]⟩,
⟨135,.derived [((0,6),false),((5,6),true),((0,7),true),((0,4),false),((6,7),false)] [133,76,134,71,126,125,58,62,30]⟩,
⟨136,.derived [((0,3),true),((0,6),true),((0,7),true),((6,7),false)] [71,70,52]⟩,
⟨137,.derived [((5,6),true),((0,7),true),((0,4),false),((6,7),false)] [133,76,16,135,108,136,12,13,109,66,7,8,9,1,107]⟩,
⟨138,.derived [((0,2),false),((0,3),false),((0,1),false),((0,5),false),((0,4),false)] [13,12,16,7,8,9,1,107]⟩,
⟨139,.derived [((0,7),true),((0,4),false),((6,7),false)] [133,76,137,19,108,136,138,67,66,46]⟩,
⟨140,.derived [((0,1),false),((0,5),false),((0,3),false),((0,7),false),((0,4),false),((5,7),true)] [13,16,15,12,18,6,3,4,2,89]⟩,
⟨141,.derived [((0,2),true),((0,1),true),((0,6),true)] [61,66,57,25]⟩,
⟨142,.derived [((0,5),false),((0,3),false),((0,6),true),((0,7),false),((0,4),false),((5,7),true)] [15,12,18,16,13,140,141,11,7,8,9,94]⟩,
⟨143,.derived [((0,1),true),((0,5),true),((0,6),true)] [75,60,61,34]⟩,
⟨144,.derived [((0,2),false),((0,1),false),((0,3),false),((0,7),false),((0,4),false)] [2,3,6,15,12,18,11,7,8,1,80]⟩
]
def entries9 : List (ProofEntry 8) := [
⟨145,.derived [((0,3),false),((0,6),true),((5,7),true),((0,7),false),((0,4),false)] [142,75,143,144,66,65,44]⟩,
⟨146,.derived [((0,5),true),((0,3),true),((0,6),true)] [70,75,69,50]⟩,
⟨147,.derived [((0,2),true),((0,3),true),((0,6),true)] [70,63,66,39]⟩,
⟨148,.derived [((0,1),false),((0,2),false),((0,5),false),((0,7),false),((0,4),false),((5,7),true)] [9,8,11,16,18,6,3,4,1,85]⟩,
⟨149,.derived [((0,6),true),((0,4),false),((5,7),true),((0,7),false)] [145,70,146,147,148,58,61,29]⟩,
⟨150,.derived [((0,4),false),((6,7),false)] [133,139,21,149]⟩,
⟨151,.derived [((0,3),true),((0,6),true),((0,4),true)] [73,68,70,48]⟩,
⟨152,.derived [((0,1),true),((0,6),true),((0,4),true)] [73,59,61,32]⟩,
⟨153,.derived [((0,5),false),((2,7),true),((0,2),false),((1,7),true),((0,1),false),((3,7),true),((0,3),false),((5,7),true)] [1,7,2,13,9,4,82]⟩,
⟨154,.derived [((0,5),true),((0,6),true),((0,4),true)] [73,72,75,53]⟩,
⟨155,.derived [((0,2),false),((0,5),false),((0,1),false),((0,3),false),((0,7),false),((5,7),true)] [6,15,11,153]⟩,
⟨156,.derived [((0,7),false),((6,7),false)] [150,133,21,73,151,152,154,155,66,64,42]⟩,
⟨157,.derived [((0,3),false),((6,7),false)] [150,156,74,122,55,73,5,119,10,133,76,19,4,9,1,14,13,7,2,81]⟩,
⟨158,.derived [((6,7),false)] [150,156,74,157,68,71,49]⟩,
⟨159,.derived [((0,7),true),((0,4),true),((0,3),true)] [68,74,71,49]⟩,
⟨160,.derived [((0,5),false),((0,2),false),((0,3),true),((0,1),false),((0,6),false)] [158,10,1,5,19,4,9,125,159,20,6,11,87]⟩
]
def entries10 : List (ProofEntry 8) := [
⟨161,.derived [((0,4),true),((0,5),true),((0,3),true)] [69,68,72,47]⟩,
⟨162,.derived [((0,7),false),((4,6),true),((0,4),false),((2,6),true),((0,2),false),((1,6),true),((0,1),false)] [158,8,3,1,18,6,11,86]⟩,
⟨163,.derived [((0,2),false),((0,3),true),((0,1),false),((0,6),false)] [5,10,160,69,161,17,162,76,71,51]⟩,
⟨164,.derived [((0,5),true),((0,2),true),((0,3),true)] [63,69,65,38]⟩,
⟨165,.derived [((0,4),false),((0,3),true),((0,1),false),((0,6),false)] [158,163,126,164,20,4,19,6,5,17,3,16,18,92]⟩,
⟨166,.derived [((0,3),true),((0,1),false),((0,6),false)] [163,63,165,68,64,37]⟩,
⟨167,.derived [((0,7),false),((5,6),true),((0,5),false),((3,6),true),((0,3),false),((1,6),true),((0,1),false)] [158,13,4,2,6,15,20,91]⟩,
⟨168,.derived [((0,7),true),((0,2),true),((0,4),true)] [74,119]⟩,
⟨169,.derived [((0,5),false),((0,7),false),((0,1),false),((0,6),false)] [166,14,5,19,167]⟩,
⟨170,.derived [((0,2),true),((0,4),true),((0,1),false),((0,6),false)] [64,168,169,65,72,41]⟩,
⟨171,.derived [((0,7),false),((2,6),true),((0,2),false),((3,6),true),((0,3),false),((1,6),true),((0,1),false)] [158,7,1,2,6,11,15,83]⟩,
⟨172,.derived [((0,5),true),((0,7),true),((0,4),true)] [74,72,76,54]⟩,
⟨173,.derived [((0,4),true),((0,1),false),((0,6),false)] [166,2,14,5,170,1,10,7,171,172,19,4,9,13,81]⟩,
⟨174,.derived [((0,5),true),((0,7),true),((0,2),true)] [67,65,76,45]⟩,
⟨175,.derived [((0,5),false),((0,1),false),((0,6),false)] [166,173,12,3,17,2,14,5,19,4,13,16,88]⟩,
⟨176,.derived [((0,1),false),((0,6),false)] [158,5,166,14,2,173,17,132,3,12,175,174,6,15,18,90]⟩
]
def entries11 : List (ProofEntry 8) := [
⟨177,.derived [((0,2),true),((0,5),true),((0,1),true)] [60,57,65,24]⟩,
⟨178,.derived [((0,2),false),((0,3),false),((0,4),false),((0,7),false),((0,6),false)] [158,12,15,14,18,17,10,7,11,8,95]⟩,
⟨179,.derived [((0,3),false),((0,4),false),((0,7),false),((0,6),false)] [158,18,17,176,14,15,12,178,177,19,13,20,16,98]⟩,
⟨180,.derived [((0,2),true),((0,3),true),((0,1),true)] [58,63,57,22]⟩,
⟨181,.derived [((0,5),false),((0,4),false),((0,7),false),((0,6),false)] [158,176,179,180,8,11,10,18,17,19,20,16,9,97]⟩,
⟨182,.derived [((0,4),false),((0,7),false),((0,6),false)] [176,179,58,181,69,60,28]⟩,
⟨183,.derived [((0,5),true),((0,4),true),((0,1),true)] [59,72,60,31]⟩,
⟨184,.derived [((0,2),false),((0,3),false),((0,7),false),((0,6),false)] [158,176,182,183,13,15,14,20,19,10,7,11,9,96]⟩,
⟨185,.derived [((0,2),true),((0,4),true),((0,1),true)] [59,57,64,23]⟩,
⟨186,.derived [((0,7),false),((0,6),false)] [176,182,59,185,184,58,68,27]⟩,
⟨187,.derived [((0,3),true),((0,6),false)] [176,186,62,58,71,30]⟩,
⟨188,.derived [((0,5),false),((0,4),false),((0,6),false)] [187,176,186,129,10,19,130]⟩,
⟨189,.derived [((0,5),true),((0,7),true),((0,1),true)] [114,76]⟩,
⟨190,.derived [((0,4),true),((0,7),true),((0,1),true)] [122,74]⟩,
⟨191,.derived [((0,6),false)] [176,186,189,188,190]⟩,
⟨192,.derived [((0,7),true)] [191,158,77]⟩
]
def entries12 : List (ProofEntry 8) := [
⟨193,.derived [((0,1),true)] [192,191,143,152,20,149]⟩,
⟨194,.derived [((0,4),false)] [193,192,191,149,20,75,146,144,66,65,44]⟩,
⟨195,.derived [((4,6),true)] [194,191,73]⟩,
⟨196,.derived [((0,3),true)] [194,191,151]⟩,
⟨197,.derived [((0,5),true)] [194,191,154]⟩,
⟨198,.derived [((5,7),false)] [197,192,20]⟩,
⟨199,.derived [((0,2),false)] [198,193,192,196,197,155]⟩,
⟨200,.derived [((2,6),true)] [199,191,66]⟩,
⟨201,.derived [((2,4),true)] [199,194,64]⟩,
⟨202,.derived [] [201,200,195,42]⟩
]
def tree : ProofTree 8 := (.split 97 (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 65 (.bucket entries3) (.split 81 (.bucket entries4) (.bucket entries5)))) (.split 145 (.split 113 (.bucket entries6) (.split 129 (.bucket entries7) (.bucket entries8))) (.split 177 (.split 161 (.bucket entries9) (.bucket entries10)) (.split 193 (.bucket entries11) (.bucket entries12)))))
end Min5ReducedH61Seed11
end Erdos23SwitchSat
