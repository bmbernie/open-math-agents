import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH58Seed06
def weights : List ℕ := [5,3,2,2,1,1,1,1,1]
def gain (i : Fin 9) : ℕ := weights.get i
def entries0 : List (ProofEntry 9) := [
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
def entries1 : List (ProofEntry 9) := [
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
def entries2 : List (ProofEntry 9) := [
⟨33,.initial (.triangle 1 2 7)⟩,
⟨34,.initial (.triangle 1 2 8)⟩,
⟨35,.initial (.triangle 1 3 4)⟩,
⟨36,.initial (.triangle 1 3 5)⟩,
⟨37,.initial (.triangle 1 3 6)⟩,
⟨38,.initial (.triangle 1 3 7)⟩,
⟨39,.initial (.triangle 1 3 8)⟩,
⟨40,.initial (.triangle 1 4 5)⟩,
⟨41,.initial (.triangle 1 4 6)⟩,
⟨42,.initial (.triangle 1 4 8)⟩,
⟨43,.initial (.triangle 1 5 6)⟩,
⟨44,.initial (.triangle 1 5 7)⟩,
⟨45,.initial (.triangle 1 5 8)⟩,
⟨46,.initial (.triangle 1 6 7)⟩,
⟨47,.initial (.triangle 1 6 8)⟩,
⟨48,.initial (.triangle 1 7 8)⟩
]
def entries3 : List (ProofEntry 9) := [
⟨49,.initial (.triangle 2 3 8)⟩,
⟨50,.initial (.triangle 2 4 6)⟩,
⟨51,.initial (.triangle 2 4 7)⟩,
⟨52,.initial (.triangle 2 4 8)⟩,
⟨53,.initial (.triangle 2 5 6)⟩,
⟨54,.initial (.triangle 2 5 7)⟩,
⟨55,.initial (.triangle 2 5 8)⟩,
⟨56,.initial (.triangle 2 6 7)⟩,
⟨57,.initial (.triangle 2 6 8)⟩,
⟨58,.initial (.triangle 2 7 8)⟩,
⟨59,.initial (.triangle 3 4 6)⟩,
⟨60,.initial (.triangle 3 4 7)⟩,
⟨61,.initial (.triangle 3 4 8)⟩,
⟨62,.initial (.triangle 3 5 6)⟩,
⟨63,.initial (.triangle 3 5 7)⟩,
⟨64,.initial (.triangle 3 5 8)⟩
]
def entries4 : List (ProofEntry 9) := [
⟨65,.initial (.triangle 3 6 7)⟩,
⟨66,.initial (.triangle 3 6 8)⟩,
⟨67,.initial (.triangle 3 7 8)⟩,
⟨68,.initial (.triangle 4 5 6)⟩,
⟨69,.initial (.triangle 4 5 7)⟩,
⟨70,.initial (.triangle 4 5 8)⟩,
⟨71,.initial (.triangle 4 6 7)⟩,
⟨72,.initial (.triangle 4 6 8)⟩,
⟨73,.initial (.triangle 4 7 8)⟩,
⟨74,.initial (.triangle 5 6 7)⟩,
⟨75,.initial (.triangle 5 6 8)⟩,
⟨76,.initial (.triangle 5 7 8)⟩,
⟨77,.initial (.triangle 6 7 8)⟩,
⟨78,.initial (.switch [0,1] [(0,1)])⟩,
⟨79,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨80,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩
]
def entries5 : List (ProofEntry 9) := [
⟨81,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨82,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨83,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨84,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨85,.initial (.switch [0,2,7] [(0,2),(0,7),(2,7)])⟩,
⟨86,.initial (.switch [0,2,8] [(0,2),(0,8),(2,8)])⟩,
⟨87,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨88,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨89,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨90,.initial (.switch [0,3,7] [(0,3),(0,7),(3,7)])⟩,
⟨91,.initial (.switch [0,3,8] [(0,3),(0,8),(3,8)])⟩,
⟨92,.initial (.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨93,.initial (.switch [0,1,4,6] [(0,4),(0,6),(1,4),(1,6),(4,6)])⟩,
⟨94,.initial (.switch [0,1,4,7] [(0,4),(0,7),(1,4),(1,7),(4,7)])⟩,
⟨95,.initial (.switch [0,1,4,8] [(0,4),(0,8),(1,4),(1,8),(4,8)])⟩,
⟨96,.initial (.switch [0,1,5,6] [(0,5),(0,6),(1,5),(1,6),(5,6)])⟩
]
def entries6 : List (ProofEntry 9) := [
⟨97,.initial (.switch [0,1,5,7] [(0,5),(0,7),(1,5),(1,7),(5,7)])⟩,
⟨98,.initial (.switch [0,1,5,8] [(0,5),(0,8),(1,5),(1,8),(5,8)])⟩,
⟨99,.initial (.switch [0,1,6,7] [(0,6),(0,7),(1,6),(1,7),(6,7)])⟩,
⟨100,.initial (.switch [0,1,6,8] [(0,6),(0,8),(1,6),(1,8),(6,8)])⟩,
⟨101,.initial (.switch [0,1,7,8] [(0,7),(0,8),(1,7),(1,8),(7,8)])⟩,
⟨102,.initial (.switch [0,2,3,4] [(0,2),(0,4),(2,3),(2,4),(3,4)])⟩,
⟨103,.initial (.switch [0,2,3,4] [(0,3),(0,4),(2,3),(2,4),(3,4)])⟩,
⟨104,.initial (.switch [0,2,3,5] [(0,2),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨105,.initial (.switch [0,2,3,5] [(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨106,.initial (.switch [0,2,3,8] [(0,2),(0,8),(2,3),(2,8),(3,8)])⟩,
⟨107,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨108,.initial (.switch [0,4,5,7] [(0,4),(0,5),(0,7),(4,5),(4,7),(5,7)])⟩,
⟨109,.initial (.switch [0,4,5,8] [(0,4),(0,5),(0,8),(4,5),(4,8),(5,8)])⟩,
⟨110,.initial (.switch [0,4,6,7] [(0,4),(0,6),(0,7),(4,6),(4,7),(6,7)])⟩,
⟨111,.initial (.switch [0,4,6,8] [(0,4),(0,6),(0,8),(4,6),(4,8),(6,8)])⟩,
⟨112,.initial (.switch [0,4,7,8] [(0,4),(0,7),(0,8),(4,7),(4,8),(7,8)])⟩
]
def entries7 : List (ProofEntry 9) := [
⟨113,.initial (.switch [0,5,6,7] [(0,5),(0,6),(0,7),(5,6),(5,7),(6,7)])⟩,
⟨114,.initial (.switch [0,5,6,8] [(0,5),(0,6),(0,8),(5,6),(5,8),(6,8)])⟩,
⟨115,.initial (.switch [0,5,7,8] [(0,5),(0,7),(0,8),(5,7),(5,8),(7,8)])⟩,
⟨116,.initial (.switch [0,6,7,8] [(0,6),(0,7),(0,8),(6,7),(6,8),(7,8)])⟩,
⟨117,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨118,.initial (.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨119,.initial (.switch [1,2,3,6] [(1,2),(1,3),(1,6),(2,3),(2,6),(3,6)])⟩,
⟨120,.initial (.switch [1,2,3,7] [(1,2),(1,3),(1,7),(2,3),(2,7),(3,7)])⟩,
⟨121,.initial (.switch [1,2,3,8] [(1,2),(1,3),(1,8),(2,3),(2,8),(3,8)])⟩,
⟨122,.initial (.switch [1,2,4,5,6] [(1,2),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨123,.initial (.switch [1,2,4,5,7] [(1,2),(1,4),(1,5),(1,7),(2,4),(2,5),(2,7),(4,5),(4,7),(5,7)])⟩,
⟨124,.initial (.switch [1,2,4,6,7] [(1,2),(1,4),(1,6),(1,7),(2,4),(2,6),(2,7),(4,6),(4,7),(6,7)])⟩,
⟨125,.initial (.switch [1,2,4,6,8] [(1,2),(1,4),(1,6),(1,8),(2,4),(2,6),(2,8),(4,6),(4,8),(6,8)])⟩,
⟨126,.initial (.switch [1,2,5,7,8] [(1,2),(1,5),(1,7),(1,8),(2,5),(2,7),(2,8),(5,7),(5,8),(7,8)])⟩,
⟨127,.initial (.switch [1,2,6,7,8] [(1,2),(1,6),(1,7),(1,8),(2,6),(2,7),(2,8),(6,7),(6,8),(7,8)])⟩,
⟨128,.initial (.switch [1,3,4,5,6] [(1,3),(1,4),(1,5),(1,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩
]
def entries8 : List (ProofEntry 9) := [
⟨129,.initial (.switch [1,3,4,5,7] [(1,3),(1,4),(1,5),(1,7),(3,4),(3,5),(3,7),(4,5),(4,7),(5,7)])⟩,
⟨130,.initial (.switch [1,3,4,6,7] [(1,3),(1,4),(1,6),(1,7),(3,4),(3,6),(3,7),(4,6),(4,7),(6,7)])⟩,
⟨131,.initial (.switch [1,3,4,6,8] [(1,3),(1,4),(1,6),(1,8),(3,4),(3,6),(3,8),(4,6),(4,8),(6,8)])⟩,
⟨132,.initial (.switch [1,3,5,7,8] [(1,3),(1,5),(1,7),(1,8),(3,5),(3,7),(3,8),(5,7),(5,8),(7,8)])⟩,
⟨133,.initial (.switch [1,3,6,7,8] [(1,3),(1,6),(1,7),(1,8),(3,6),(3,7),(3,8),(6,7),(6,8),(7,8)])⟩,
⟨134,.derived [((1,3),true),((1,7),true),((2,7),true),((2,5),true),((2,4),true),((2,3),true),((3,7),true),((3,5),true),((3,4),true),((4,7),true),((4,5),true),((5,7),true)] [78,120,1,102,104,3,4,129]⟩,
⟨135,.derived [((1,7),true),((2,7),true),((5,7),true),((2,5),true),((2,4),true),((2,3),true),((3,7),true),((3,5),true),((3,4),true),((4,7),true),((4,5),true)] [78,134,2,81,103,105,1,3,4,123]⟩,
⟨136,.derived [((2,8),false),((3,8),false),((4,8),false),((5,8),false),((6,8),false),((7,8),false)] [78,67,66,64,61,73,72,70,76,77,49,52,55,57,58,135,6,85,90,1,2,119,117,5,3,110]⟩,
⟨137,.derived [((0,4),false),((1,3),true),((0,2),false),((2,3),true),((3,4),true)] [78,1,3,9,117]⟩,
⟨138,.derived [((0,7),true),((2,3),true),((2,7),true),((3,7),true),((3,5),true),((3,4),true),((4,7),true),((4,5),true),((5,7),true)] [78,85,90,1,2,137,108,4,10,118]⟩,
⟨139,.derived [((2,3),true),((2,7),true),((2,8),true),((3,7),true),((3,5),true),((3,4),true),((4,7),true),((4,5),true),((5,7),true),((7,8),false)] [78,138,6,28,86,1,120,2,87,88,3,9,4,10,123]⟩,
⟨140,.derived [((1,3),false),((2,3),false),((2,7),true),((3,7),true),((3,5),true),((3,4),true),((4,7),true),((4,5),true),((5,7),true)] [78,29,2,79,87,88,90,3,9,4,10,6,123]⟩,
⟨141,.derived [((2,7),true),((2,8),true),((3,5),true),((3,4),true),((3,8),false),((4,7),true),((4,5),true),((5,7),true),((7,8),false)] [67,139,140,80,8,18,86]⟩,
⟨142,.derived [((0,3),false),((2,3),false),((2,8),true),((3,8),false)] [8,18,86]⟩,
⟨143,.derived [((2,3),false),((2,7),false),((2,8),true),((3,7),true),((3,8),false)] [142,80,90,29,12,79]⟩,
⟨144,.derived [((0,3),true),((2,3),true),((2,7),false),((3,7),true)] [81,90,12]⟩
]
def entries9 : List (ProofEntry 9) := [
⟨145,.derived [((3,8),false),((4,8),false),((5,8),false),((6,8),false),((7,8),false)] [78,73,70,76,61,64,67,136,141,143,144,2,18,86,1,137,12,108,4,10,118]⟩,
⟨146,.derived [((0,4),false),((0,2),false),((1,3),true),((2,3),true)] [80,14,137]⟩,
⟨147,.derived [((1,8),false),((0,2),false),((1,3),true),((2,3),true),((4,8),false),((7,8),false)] [78,146,1,80,73,42,48,94,12,17,120]⟩,
⟨148,.derived [((0,7),false),((2,7),true),((1,2),true),((1,3),true),((2,3),true)] [78,80,6,17,120]⟩,
⟨149,.derived [((0,2),false),((1,3),true),((2,3),true),((3,8),true),((4,8),false),((5,8),false),((7,8),false)] [78,80,73,70,76,1,146,147,121,55,58,148,108,4,15,118]⟩,
⟨150,.derived [((0,7),true),((0,2),true),((2,3),true),((3,8),true),((4,8),false),((5,8),false),((7,8),false)] [73,70,76,85,58,106,22,25,108]⟩,
⟨151,.derived [((1,3),true),((2,3),true),((3,8),true),((4,8),false),((5,8),false),((7,8),false)] [78,73,70,76,80,149,150,6,17,28,86,52,55,82,83,3,14,4,15,129]⟩,
⟨152,.derived [((0,8),false),((4,8),false),((5,8),false),((7,8),false)] [73,70,76,22,25,28,108]⟩,
⟨153,.derived [((4,8),false),((5,8),false),((6,8),false),((7,8),false)] [78,76,70,73,145,152,91,2,151,8,86,52,55,58,82,83,85,3,14,4,15,6,17,129]⟩,
⟨154,.derived [((0,5),false),((4,5),true),((3,4),true),((3,7),true),((0,3),false),((1,4),true),((4,7),true),((1,7),true),((5,7),true)] [78,2,4,15,129]⟩,
⟨155,.derived [((0,2),true),((1,5),false),((0,5),true)] [79,83,31]⟩,
⟨156,.derived [((0,2),false),((0,3),false),((0,4),false)] [78,2,8,146]⟩,
⟨157,.derived [((0,3),false),((0,4),false),((4,7),true),((0,8),true),((0,7),false),((5,7),true),((5,8),false)] [78,3,6,17,14,156,86,55,83,19,154]⟩,
⟨158,.derived [((0,2),true),((0,3),true)] [80,79,81,29]⟩,
⟨159,.derived [((0,4),false),((4,7),true),((0,8),true),((0,7),false),((5,7),true),((5,8),false)] [78,6,3,157,91,64,88,4,19,158,1,12,9,10,123]⟩,
⟨160,.derived [((0,3),true),((0,4),true),((0,8),true),((4,8),true)] [80,91,87,39,35,95]⟩
]
def entries10 : List (ProofEntry 9) := [
⟨161,.derived [((0,2),false),((0,3),false),((0,7),false)] [78,2,1,8,12,148]⟩,
⟨162,.derived [((0,4),true),((0,8),true),((0,7),false),((4,8),true)] [160,161,79,86,82,30,34,95]⟩,
⟨163,.derived [((0,7),false),((4,8),true),((5,8),false),((7,8),false)] [76,28,162,21,159]⟩,
⟨164,.derived [((0,2),true),((0,8),true),((0,7),true),((7,8),false)] [86,85,58]⟩,
⟨165,.derived [((0,8),true),((0,4),false),((0,7),true),((7,8),false)] [164,156,91,90,67]⟩,
⟨166,.derived [((0,8),false),((0,7),true),((5,7),true),((5,8),false),((6,7),true),((6,8),false)] [75,25,27,113]⟩,
⟨167,.derived [((0,6),false),((0,3),false),((0,2),false)] [78,8,2,1,5,16,11,119]⟩,
⟨168,.derived [((5,8),false),((6,8),false),((7,8),false)] [78,77,75,76,153,163,166,164,165,1,160,2,8,167,113,4,15,10,118]⟩,
⟨169,.derived [((0,5),false),((0,3),false),((0,2),false)] [78,8,2,1,4,15,10,118]⟩,
⟨170,.derived [((1,5),true),((5,7),true),((0,5),true),((0,7),true),((0,8),true),((5,8),true),((7,8),false)] [98,97,48]⟩,
⟨171,.derived [((5,7),true),((4,8),true),((0,7),true),((0,8),true),((0,4),true),((6,8),false),((7,8),false)] [168,164,160,169,109,167,77,113,68,170,40,43,93]⟩,
⟨172,.derived [((1,5),false),((5,7),false),((4,5),false),((0,7),true),((0,4),true)] [69,40,44,94]⟩,
⟨173,.derived [((4,8),true),((0,7),true),((0,8),true),((0,4),true),((6,8),false),((7,8),false)] [164,168,77,160,167,169,109,171,69,110,68,172,98,96,47]⟩,
⟨174,.derived [((0,7),true),((0,8),true),((0,4),true),((6,8),false),((7,8),false)] [77,164,173,72,73,110,167,91,87,61]⟩,
⟨175,.derived [((0,3),true),((4,8),false),((0,8),true),((0,4),true)] [91,87,61]⟩,
⟨176,.derived [((0,7),false),((0,8),true),((0,4),true)] [162,175,161,86,82,52]⟩
]
def entries11 : List (ProofEntry 9) := [
⟨177,.derived [((0,8),true),((0,4),true),((7,8),false),((6,8),false)] [174,176]⟩,
⟨178,.derived [((0,2),true),((4,6),false),((0,6),true),((0,4),true)] [82,84,50]⟩,
⟨179,.derived [((0,3),false),((0,2),false),((0,8),false)] [78,13,1,7,2,18,8,121]⟩,
⟨180,.derived [((4,6),false),((0,6),true),((0,8),false),((0,4),true)] [178,179,87,89,59]⟩,
⟨181,.derived [((0,3),true),((4,7),false),((0,7),true),((0,4),true)] [87,90,60]⟩,
⟨182,.derived [((0,4),true),((6,8),false),((7,8),false)] [77,177,27,28,180,110,181,179,82,85,51]⟩,
⟨183,.derived [((0,2),true),((0,7),true),((0,6),true),((6,7),true)] [79,85,84,33,32,99]⟩,
⟨184,.derived [((0,7),true),((0,6),true),((0,4),false),((6,7),true)] [183,156,80,90,89,38,37,99]⟩,
⟨185,.derived [((0,3),true),((0,8),true),((0,6),true),((6,8),false)] [91,89,66]⟩,
⟨186,.derived [((0,6),true),((6,8),false),((7,8),false)] [182,77,184,28,185,156,86,84,57]⟩,
⟨187,.derived [((0,3),false),((0,7),false),((0,6),false),((0,4),false),((6,7),true)] [78,21,6,20,5,3,2,17,14,16,130]⟩,
⟨188,.derived [((6,8),false),((7,8),false)] [78,77,182,3,186,5,20,27,165,6,21,187,158,1,12,9,11,124]⟩,
⟨189,.derived [((0,2),false),((0,8),true),((0,6),false),((7,8),false)] [78,5,1,11,167,91,67,90,6,26,176,21,12,3,20,9,124]⟩,
⟨190,.derived [((0,8),true),((0,6),false),((7,8),false)] [189,158,164,26,176,187]⟩,
⟨191,.derived [((0,4),false),((0,3),false),((0,8),false),((0,6),false),((6,8),true)] [78,16,18,2,7,5,3,20,14,22,131]⟩,
⟨192,.derived [((0,2),true),((0,7),true),((0,8),false),((0,6),false),((6,8),true)] [79,158,85,33,191,82,51,30,94]⟩
]
def entries12 : List (ProofEntry 9) := [
⟨193,.derived [((0,4),true),((0,3),true),((0,7),true)] [80,90,38,87,181,35,94]⟩,
⟨194,.derived [((0,6),false),((7,8),false)] [78,188,5,190,7,28,192,1,13,11,167,193,3,20,9,22,125]⟩,
⟨195,.derived [((0,3),true),((0,7),true),((0,6),true)] [89,90,193,65,184]⟩,
⟨196,.derived [((0,8),false),((7,8),false)] [194,28,195,179,84,183,85,56]⟩,
⟨197,.derived [((0,2),true),((7,8),false)] [196,194,188,79,86,84,34,32,100]⟩,
⟨198,.derived [((0,3),true),((1,8),false),((0,8),true)] [80,91,39]⟩,
⟨199,.derived [((5,7),true),((6,7),true),((0,5),true),((0,7),true),((1,7),true),((1,6),false),((0,6),true)] [97,113,43]⟩,
⟨200,.derived [((1,8),false),((1,6),false),((7,8),false)] [78,197,196,194,188,48,198,2,161,8,169,156,147,111,41,94,71,199,76,69,109]⟩,
⟨201,.derived [((5,8),true),((0,5),true),((1,6),false),((7,8),false)] [200,196,194,188,114,98,43]⟩,
⟨202,.derived [((4,8),true),((0,4),true),((1,6),false),((7,8),false)] [200,196,194,188,95,111,41]⟩,
⟨203,.derived [((0,7),true),((1,6),false),((7,8),false)] [197,196,194,165,195,169,201,76,202,70,73,108]⟩,
⟨204,.derived [((1,6),false),((7,8),false)] [197,194,203,161,80,89,37]⟩,
⟨205,.derived [((5,8),false),((7,8),false)] [197,196,188,194,204,100,198,169,161,48,76,45,97]⟩,
⟨206,.derived [((7,8),false)] [78,188,194,196,197,204,100,198,2,8,169,156,147,111,205,114,109,68]⟩,
⟨207,.derived [((0,2),true),((1,7),false),((0,7),true)] [79,85,33]⟩,
⟨208,.derived [((1,7),false),((0,8),false),((0,7),true)] [207,179,80,90,38]⟩
]
def entries13 : List (ProofEntry 9) := [
⟨209,.derived [((0,5),true),((5,7),true),((0,7),true),((5,8),true)] [206,115,208,97,155,179,80,88,36]⟩,
⟨210,.derived [((0,2),false),((0,5),false),((0,7),true)] [78,4,1,10,169,193,195,3,20,9,19,5,11,23,122]⟩,
⟨211,.derived [((0,4),false),((0,6),false),((0,3),false),((0,5),false)] [78,16,23,5,15,2,4,3,20,14,19,128]⟩,
⟨212,.derived [((0,4),true),((1,7),true),((0,2),true),((0,7),true)] [85,79,82,51,30,94]⟩,
⟨213,.derived [((0,6),true),((0,2),true),((0,7),true)] [85,84,183,56]⟩,
⟨214,.derived [((0,5),false),((0,7),true)] [210,158,213,207,211,212]⟩,
⟨215,.derived [((0,2),true),((5,7),false),((0,7),true)] [214,85,83,54]⟩,
⟨216,.derived [((6,7),true),((1,7),true),((0,8),true),((0,6),true),((0,7),true)] [206,101,99,116,47]⟩,
⟨217,.derived [((1,7),true),((0,3),false),((5,8),true),((0,7),true)] [206,214,209,215,156,179,167,101,216,74,114,47,96,172,109,107,72]⟩,
⟨218,.derived [((4,5),true),((1,5),true),((0,4),true),((0,8),true),((5,8),true),((0,5),true)] [98,109,92,42]⟩,
⟨219,.derived [((0,3),true),((5,7),false),((0,7),true)] [214,90,88,63]⟩,
⟨220,.derived [((6,7),true),((5,8),true),((0,7),true)] [206,214,209,215,219,179,156,217,44,218,69,112,167,116,110,72]⟩,
⟨221,.derived [((0,5),true),((5,8),true),((0,7),true)] [209,215,219,167,217,44,220,46,74,96]⟩,
⟨222,.derived [((1,7),false),((5,7),false),((6,7),false),((0,6),true),((0,5),true)] [74,44,46,96]⟩,
⟨223,.derived [((4,6),false),((1,6),false),((1,7),true),((6,7),false),((0,4),true),((0,7),true)] [41,71,94]⟩,
⟨224,.derived [((5,7),false),((6,7),false),((0,6),true),((0,7),true)] [206,213,195,156,179,214,221,74,222,101,45,96,47,223,111,107,70]⟩
]
def entries14 : List (ProofEntry 9) := [
⟨225,.derived [((1,7),true),((5,7),true),((0,8),true),((0,7),true)] [206,214,221,97,101,45]⟩,
⟨226,.derived [((4,6),true),((5,6),true),((1,5),false),((1,6),true),((0,4),true),((0,6),true),((0,5),true)] [93,107,40]⟩,
⟨227,.derived [((1,5),false),((6,7),false),((0,6),true),((0,7),true)] [206,213,195,179,224,225,46,156,214,221,45,100,75,226,72,71,112]⟩,
⟨228,.derived [((4,6),false),((5,6),false),((5,7),true),((6,7),false),((0,4),true),((0,7),true)] [214,71,68,108]⟩,
⟨229,.derived [((6,7),false),((0,6),true),((0,7),true)] [213,195,156,179,214,221,224,225,46,227,96,75,100,228,93,111,42]⟩,
⟨230,.derived [((4,6),true),((0,6),true),((0,7),true)] [206,229,214,221,213,195,179,116,75,113,156,107,110,69]⟩,
⟨231,.derived [((0,6),true),((0,7),true)] [206,214,221,195,213,179,156,229,116,216,75,113,44,96,47,230,72,41,95]⟩,
⟨232,.derived [((0,2),true),((1,7),true),((0,7),true)] [214,155,215,97]⟩,
⟨233,.derived [((1,7),true),((0,7),true)] [231,214,232,167,80,88,219,36,97]⟩,
⟨234,.derived [((0,5),true),((0,7),true)] [221,231,233,207,208,167,91,88,64]⟩,
⟨235,.derived [((0,7),true)] [214,234]⟩,
⟨236,.derived [((1,7),false)] [235,78,6]⟩,
⟨237,.derived [((0,8),false),((0,2),false),((0,6),false)] [235,78,206,236,12,11,1,26,5,7,13,27,127]⟩,
⟨238,.derived [((0,5),true),((0,8),true),((0,3),true)] [198,91,80,88,36,64,98]⟩,
⟨239,.derived [((0,3),true),((0,6),false)] [235,78,5,158,1,11,237,176,238,3,19,20,9,4,23,10,122]⟩,
⟨240,.derived [((0,6),false)] [235,78,206,236,5,26,239,2,16,17,187,176,7,27,18,133]⟩
]
def entries15 : List (ProofEntry 9) := [
⟨241,.derived [((0,5),false),((0,8),false),((0,3),false)] [78,235,206,236,18,7,17,2,4,24,25,15,132]⟩,
⟨242,.derived [((0,5),true),((0,2),true)] [240,79,84,32,83,155,53,96]⟩,
⟨243,.derived [((0,3),false)] [235,240,161,79,84,32,242,241,86,57,34,100]⟩,
⟨244,.derived [((1,3),true)] [243,80]⟩,
⟨245,.derived [((0,2),true)] [243,158]⟩,
⟨246,.derived [((3,6),true)] [243,240,89]⟩,
⟨247,.derived [((1,2),false)] [245,78,1]⟩,
⟨248,.derived [((2,7),false)] [245,235,12]⟩,
⟨249,.derived [((1,6),false)] [246,244,37]⟩,
⟨250,.derived [((0,8),true)] [243,249,240,185,198,100]⟩,
⟨251,.derived [((1,8),false)] [250,78,7]⟩,
⟨252,.derived [((2,8),false)] [250,245,13]⟩,
⟨253,.derived [((0,5),false)] [78,235,245,250,206,251,248,247,252,236,4,24,10,25,126]⟩,
⟨254,.derived [((3,5),true)] [253,243,88]⟩,
⟨255,.derived [((1,5),false)] [254,244,36]⟩,
⟨256,.derived [((5,6),false)] [254,246,62]⟩
]
def entries16 : List (ProofEntry 9) := [
⟨257,.derived [] [255,256,249,240,253,96]⟩
]
def tree : ProofTree 9 := (.split 129 (.split 65 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.bucket entries3))) (.split 97 (.split 81 (.bucket entries4) (.bucket entries5)) (.split 113 (.bucket entries6) (.bucket entries7)))) (.split 193 (.split 161 (.split 145 (.bucket entries8) (.bucket entries9)) (.split 177 (.bucket entries10) (.bucket entries11))) (.split 225 (.split 209 (.bucket entries12) (.bucket entries13)) (.split 241 (.bucket entries14) (.split 257 (.bucket entries15) (.bucket entries16))))))
end ExtraMinH58Seed06
end Erdos23SwitchSat
