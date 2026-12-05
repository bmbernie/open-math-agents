import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak8_012
def weights : List ℕ := [4,4,4,2,2,2,1]
def gain (i : Fin 7) : ℕ := weights.get i
def entries0 : List (ProofEntry 7) := [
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
def entries1 : List (ProofEntry 7) := [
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
def entries2 : List (ProofEntry 7) := [
⟨33,.initial (.triangle 4 5 6)⟩,
⟨34,.initial (.switch [0,1,2] [(0,1),(0,2)])⟩,
⟨35,.initial (.switch [0,1,2] [(0,1),(1,2)])⟩,
⟨36,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨37,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨38,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨39,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨40,.initial (.switch [0,1,6] [(0,1),(0,6),(1,6)])⟩,
⟨41,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨42,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨43,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨44,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨45,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨46,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨47,.initial (.switch [1,2,5] [(1,2),(1,5),(2,5)])⟩,
⟨48,.initial (.switch [1,2,6] [(1,2),(1,6),(2,6)])⟩
]
def entries3 : List (ProofEntry 7) := [
⟨49,.initial (.switch [0,1,3,4] [(0,3),(0,4),(1,3),(1,4),(3,4)])⟩,
⟨50,.initial (.switch [0,1,3,5] [(0,3),(0,5),(1,3),(1,5),(3,5)])⟩,
⟨51,.initial (.switch [0,1,3,6] [(0,3),(0,6),(1,3),(1,6),(3,6)])⟩,
⟨52,.initial (.switch [0,1,4,5] [(0,4),(0,5),(1,4),(1,5),(4,5)])⟩,
⟨53,.initial (.switch [0,1,4,6] [(0,4),(0,6),(1,4),(1,6),(4,6)])⟩,
⟨54,.initial (.switch [0,1,5,6] [(0,5),(0,6),(1,5),(1,6),(5,6)])⟩,
⟨55,.initial (.switch [0,2,3,4] [(0,3),(0,4),(2,3),(2,4),(3,4)])⟩,
⟨56,.initial (.switch [0,2,3,5] [(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨57,.initial (.switch [0,2,3,6] [(0,3),(0,6),(2,3),(2,6),(3,6)])⟩,
⟨58,.initial (.switch [0,2,4,5] [(0,4),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨59,.initial (.switch [0,2,4,6] [(0,4),(0,6),(2,4),(2,6),(4,6)])⟩,
⟨60,.initial (.switch [0,2,5,6] [(0,2),(0,5),(0,6),(2,5),(5,6)])⟩,
⟨61,.initial (.switch [0,2,5,6] [(0,5),(0,6),(2,5),(2,6),(5,6)])⟩,
⟨62,.initial (.switch [0,3,4,5] [(0,3),(0,4),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨63,.initial (.switch [0,3,4,6] [(0,3),(0,4),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨64,.initial (.switch [0,3,5,6] [(0,3),(0,5),(0,6),(3,5),(3,6),(5,6)])⟩
]
def entries4 : List (ProofEntry 7) := [
⟨65,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨66,.initial (.switch [1,2,3,4] [(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨67,.initial (.switch [1,2,3,5] [(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨68,.initial (.switch [1,2,3,6] [(1,3),(1,6),(2,3),(2,6),(3,6)])⟩,
⟨69,.initial (.switch [1,2,4,5] [(1,2),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨70,.initial (.switch [1,2,4,5] [(1,4),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨71,.initial (.switch [1,2,4,6] [(1,4),(1,6),(2,4),(2,6),(4,6)])⟩,
⟨72,.initial (.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)])⟩,
⟨73,.initial (.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)])⟩,
⟨74,.initial (.switch [1,3,5,6] [(1,3),(1,5),(1,6),(3,5),(3,6),(5,6)])⟩,
⟨75,.initial (.switch [1,4,5,6] [(1,4),(1,5),(1,6),(4,5),(4,6),(5,6)])⟩,
⟨76,.initial (.switch [2,3,4,5] [(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)])⟩,
⟨77,.initial (.switch [2,3,4,6] [(2,3),(2,4),(2,6),(3,4),(3,6),(4,6)])⟩,
⟨78,.initial (.switch [2,3,5,6] [(2,3),(2,5),(2,6),(3,5),(3,6),(5,6)])⟩,
⟨79,.initial (.switch [2,4,5,6] [(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨80,.derived [((1,6),false),((2,4),true),((2,5),true),((4,6),false),((5,6),false)] [33,24,25,70]⟩
]
def entries5 : List (ProofEntry 7) := [
⟨81,.derived [((0,6),false),((1,5),true),((1,3),true),((3,6),false),((5,6),false)] [32,12,15,50]⟩,
⟨82,.derived [((0,6),true),((1,6),true),((2,6),true)] [48,40,44,1]⟩,
⟨83,.derived [((2,4),true),((2,5),true),((2,6),true),((4,6),false),((5,6),false)] [33,80,82,14,15,58]⟩,
⟨84,.derived [((0,5),true),((0,2),false),((1,5),true),((1,4),true),((4,5),true)] [39,52,1,7,46]⟩,
⟨85,.derived [((2,6),true),((1,6),false),((0,6),true),((4,6),false),((5,6),false)] [25,24,33,44,84,8,83,47,7,1,38]⟩,
⟨86,.derived [((1,6),false),((0,6),true),((5,6),false),((4,6),false)] [85,30,31,80]⟩,
⟨87,.derived [((1,5),true),((2,5),true),((2,4),true),((0,1),false),((4,5),true)] [70,69,3,1,42]⟩,
⟨88,.derived [((2,5),true),((2,4),true),((4,5),true),((0,1),false)] [87,4,43,58,1,3,46]⟩,
⟨89,.derived [((0,6),true),((4,6),false),((5,6),false)] [33,86,82,40,30,31,88]⟩,
⟨90,.derived [((0,1),false),((0,2),false),((0,6),false)] [9,5,1,48]⟩,
⟨91,.derived [((2,4),true),((0,5),true),((0,4),true),((0,6),false),((4,5),true)] [42,58,90,35,39,18]⟩,
⟨92,.derived [((0,1),true),((2,4),false),((0,4),true)] [35,38,17]⟩,
⟨93,.derived [((4,6),false),((5,6),false)] [33,89,14,15,91,30,92,5,90,48,43,17,18,52]⟩,
⟨94,.derived [((1,3),true),((3,6),true),((2,6),true),((1,4),true),((1,6),true),((2,4),false),((4,6),true)] [68,73,26]⟩,
⟨95,.derived [((1,3),false),((0,2),true),((0,1),false)] [36,2,16,41]⟩,
⟨96,.derived [((0,6),false),((0,1),false),((2,4),false),((5,6),false)] [93,15,5,90,36,43,17,18,31,95,81,94]⟩
]
def entries6 : List (ProofEntry 7) := [
⟨97,.derived [((3,6),true),((1,6),true),((1,3),true),((1,4),true),((0,6),true),((4,6),true)] [53,73,51,10]⟩,
⟨98,.derived [((1,2),false),((0,1),false),((2,4),false),((5,6),false)] [96,93,17,1,44,95,31,19,43,4,97,32,28,67]⟩,
⟨99,.derived [((1,4),true),((0,1),false),((2,4),false),((5,6),false)] [98,36,7,96,93,53,25,47,29,8,84]⟩,
⟨100,.derived [((2,3),false),((2,5),false),((0,2),false),((2,4),false)] [8,29,7,6,27,26,62]⟩,
⟨101,.derived [((1,6),false),((0,1),false),((2,4),false),((5,6),false)] [98,36,96,25,47,31,100,45,22,2,57]⟩,
⟨102,.derived [((1,3),false),((1,5),false),((1,4),false),((0,4),true),((0,1),false)] [4,23,2,20,21,62]⟩,
⟨103,.derived [((0,1),false),((2,4),false),((5,6),false)] [96,98,36,7,99,101,82,31,47,102,45,28,6,51]⟩,
⟨104,.derived [((2,4),false),((5,6),false)] [103,34,92,7]⟩,
⟨105,.derived [((0,3),false),((0,6),false),((0,4),false),((0,2),false),((5,6),false)] [9,104,93,6,12,10,77]⟩,
⟨106,.derived [((1,5),false),((2,5),true),((0,4),false),((0,1),true),((0,2),false),((5,6),false)] [35,104,93,25,40,9,71,23,105,37,16,20,21,76]⟩,
⟨107,.derived [((1,3),false),((1,4),false),((1,6),false),((1,2),false),((5,6),false)] [19,104,93,22,16,20,77]⟩,
⟨108,.derived [((2,5),true),((0,4),false),((0,1),true),((0,2),false),((5,6),false)] [35,104,106,39,15,13,40,70,107,37,6,10,11,76]⟩,
⟨109,.derived [((2,5),false),((0,1),true),((0,2),false)] [35,8,18,39]⟩,
⟨110,.derived [((0,6),true),((0,4),true),((0,1),true),((5,6),false)] [35,104,93,59,40,19]⟩,
⟨111,.derived [((0,1),true),((0,2),false),((5,6),false)] [104,109,108,38,110,15,91,39,23]⟩,
⟨112,.derived [((0,2),false),((5,6),false)] [104,93,111,90,1,46,3,59,31,88,47,23]⟩
]
def entries7 : List (ProofEntry 7) := [
⟨113,.derived [((2,5),true),((5,6),false)] [104,112,42,34,88,43,13]⟩,
⟨114,.derived [((5,6),false)] [93,104,112,34,42,3,113,31,44,71,5]⟩,
⟨115,.derived [((2,3),true),((2,4),true),((1,4),true),((0,4),false),((1,3),true),((0,2),true)] [41,66,10]⟩,
⟨116,.derived [((0,6),false),((3,5),true),((2,3),false),((2,4),true),((0,4),false),((1,5),true),((1,3),true),((0,1),false)] [114,3,14,5,71,28,74]⟩,
⟨117,.derived [((2,4),true),((0,4),false),((0,2),true),((2,5),false),((0,1),false)] [114,3,36,18,95,115,27,116,44,19,28,74]⟩,
⟨118,.derived [((2,3),false),((2,4),false),((1,4),true),((1,5),true),((1,3),true),((2,5),false)] [29,27,26,72]⟩,
⟨119,.derived [((0,6),true),((0,5),true),((1,5),true),((0,2),true)] [114,36,44,54,19]⟩,
⟨120,.derived [((0,4),false),((0,2),true),((2,5),false),((0,1),false)] [114,36,18,95,3,117,29,118,41,10,72,11,119,14,5,75]⟩,
⟨121,.derived [((0,6),false),((3,5),true),((0,3),false),((1,5),true),((1,3),true),((0,1),false)] [114,5,12,74]⟩,
⟨122,.derived [((0,2),true),((2,5),false),((0,1),false)] [114,36,95,18,120,42,29,17,118,52,41,11,121,44,30,19,75]⟩,
⟨123,.derived [((0,3),false),((0,2),false),((0,1),false)] [1,2,6,45]⟩,
⟨124,.derived [((3,5),true),((1,5),true),((0,3),true),((0,5),true),((0,6),true)] [114,54,64,50,22]⟩,
⟨125,.derived [((2,4),false),((0,4),true),((2,6),false),((0,5),true),((0,6),true),((2,5),false)] [114,29,30,65]⟩,
⟨126,.derived [((0,4),true),((1,5),true),((0,3),true),((0,5),true),((1,2),true),((0,6),true),((2,5),false)] [114,124,27,54,45,22,57,125,46,55,20]⟩,
⟨127,.derived [((0,4),false),((0,2),false),((0,1),false)] [1,3,7,46]⟩,
⟨128,.derived [((1,4),false),((2,5),false),((0,1),false)] [114,122,90,1,8,123,127,126,23,102,65,45,24,48,51,28]⟩
]
def entries8 : List (ProofEntry 7) := [
⟨129,.derived [((2,5),false),((0,1),false)] [122,90,1,8,123,127,128,46,100,125,45,48,57,22]⟩,
⟨130,.derived [((2,3),true),((1,2),true),((0,5),true),((0,3),true),((2,5),true)] [47,56,45,21]⟩,
⟨131,.derived [((2,4),false),((2,3),false),((0,4),true),((2,6),false),((0,6),true),((0,3),true)] [28,30,26,63]⟩,
⟨132,.derived [((0,5),true),((0,6),true),((0,3),true),((0,1),false)] [114,129,60,61,1,127,47,130,131,46,58,23]⟩,
⟨133,.derived [((0,6),true),((0,3),true),((0,1),false)] [129,132,4,47,1,95,41,44,28,19,51]⟩,
⟨134,.derived [((0,4),true),((1,3),true),((0,2),true),((0,3),true)] [41,36,42,17,26,49]⟩,
⟨135,.derived [((0,3),true),((0,1),false)] [114,129,133,5,90,95,43,4,134,3,13,14,75]⟩,
⟨136,.derived [((0,1),false)] [114,129,135,2,123,36,43,4,11,67,121,44,19,28,74]⟩,
⟨137,.derived [((0,2),true)] [136,34]⟩,
⟨138,.derived [((1,2),true)] [136,35]⟩,
⟨139,.derived [((2,5),false)] [136,137,109]⟩,
⟨140,.derived [((0,4),false),((0,5),false),((0,3),false)] [137,139,11,6,7,10,13,76]⟩,
⟨141,.derived [((0,6),true),((0,3),false)] [138,114,139,136,40,19,61,140,92,38,59,24]⟩,
⟨142,.derived [((0,4),true),((0,5),true)] [136,139,39,92,38,58,23]⟩,
⟨143,.derived [((0,3),false)] [114,139,137,6,141,9,12,78,11,142,7,10,14,77]⟩,
⟨144,.derived [((1,3),true)] [143,136,37]⟩
]
def entries9 : List (ProofEntry 7) := [
⟨145,.derived [((2,3),false)] [144,138,16]⟩,
⟨146,.derived [((0,5),true)] [136,143,139,145,144,39,56,21]⟩,
⟨147,.derived [((0,6),false),((0,4),false)] [146,137,114,139,13,7,9,14,79]⟩,
⟨148,.derived [((0,6),true)] [136,138,144,143,145,40,19,22,57]⟩,
⟨149,.derived [((0,4),false)] [148,147]⟩,
⟨150,.derived [((2,4),false)] [149,136,92]⟩,
⟨151,.derived [((1,4),true)] [149,136,38]⟩,
⟨152,.derived [((3,4),true)] [150,145,149,143,55]⟩,
⟨153,.derived [] [152,151,144,20]⟩
]
def tree : ProofTree 7 := (.split 81 (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.split 65 (.bucket entries3) (.bucket entries4)))) (.split 113 (.split 97 (.bucket entries5) (.bucket entries6)) (.split 129 (.bucket entries7) (.split 145 (.bucket entries8) (.bucket entries9)))))
end m92Weak8_012
end Erdos23SwitchSat
