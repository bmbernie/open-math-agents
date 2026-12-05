import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH59Seed07
def weights : List ℕ := [4,4,1,1,1,1,1]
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
⟨26,.initial (.triangle 3 4 6)⟩,
⟨27,.initial (.triangle 3 5 6)⟩,
⟨28,.initial (.triangle 4 5 6)⟩,
⟨29,.initial (.switch [0,1] [(0,1)])⟩,
⟨30,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨31,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨32,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩
]
def entries2 : List (ProofEntry 7) := [
⟨33,.initial (.switch [0,1,5] [(0,5),(1,5)])⟩,
⟨34,.initial (.switch [0,1,6] [(0,6),(1,6)])⟩,
⟨35,.initial (.switch [0,2,3,4] [(0,2),(0,3),(0,4),(2,3),(2,4),(3,4)])⟩,
⟨36,.initial (.switch [0,2,3,5] [(0,2),(0,3),(0,5),(2,3),(2,5),(3,5)])⟩,
⟨37,.initial (.switch [0,2,3,6] [(0,2),(0,3),(0,6),(2,3),(2,6),(3,6)])⟩,
⟨38,.initial (.switch [0,2,4,5] [(0,2),(0,4),(0,5),(2,4),(2,5),(4,5)])⟩,
⟨39,.initial (.switch [0,2,4,6] [(0,2),(0,4),(0,6),(2,4),(2,6),(4,6)])⟩,
⟨40,.initial (.switch [0,2,5,6] [(0,2),(0,5),(0,6),(2,5),(2,6),(5,6)])⟩,
⟨41,.initial (.switch [0,3,4,5] [(0,3),(0,4),(0,5),(3,4),(3,5),(4,5)])⟩,
⟨42,.initial (.switch [0,3,4,6] [(0,3),(0,4),(0,6),(3,4),(3,6),(4,6)])⟩,
⟨43,.initial (.switch [0,3,5,6] [(0,3),(0,5),(0,6),(3,5),(3,6),(5,6)])⟩,
⟨44,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨45,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨46,.initial (.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨47,.initial (.switch [1,2,3,6] [(1,2),(1,3),(1,6),(2,3),(2,6),(3,6)])⟩,
⟨48,.initial (.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)])⟩
]
def entries3 : List (ProofEntry 7) := [
⟨49,.initial (.switch [1,2,4,6] [(1,2),(1,4),(1,6),(2,4),(2,6),(4,6)])⟩,
⟨50,.initial (.switch [1,2,5,6] [(1,2),(1,5),(1,6),(2,5),(2,6),(5,6)])⟩,
⟨51,.initial (.switch [1,3,4,5] [(1,3),(1,4),(1,5),(3,4),(3,5),(4,5)])⟩,
⟨52,.initial (.switch [1,3,4,6] [(1,3),(1,4),(1,6),(3,4),(3,6),(4,6)])⟩,
⟨53,.initial (.switch [1,3,5,6] [(1,3),(1,5),(1,6),(3,5),(3,6),(5,6)])⟩,
⟨54,.initial (.switch [1,4,5,6] [(1,4),(1,5),(1,6),(4,5),(4,6),(5,6)])⟩,
⟨55,.derived [((0,6),false),((3,6),false),((4,6),false),((5,6),false)] [27,26,28,12,14,15,41]⟩,
⟨56,.derived [((3,6),false),((4,6),false),((5,6),false)] [28,26,27,55,34,22,24,25,51]⟩,
⟨57,.derived [((0,2),false),((1,5),true),((1,4),true),((4,5),true)] [29,33,32,1,7,8,48]⟩,
⟨58,.derived [((1,3),false),((2,6),true),((0,2),true),((0,6),true),((3,6),true)] [29,30,2,16,37]⟩,
⟨59,.derived [((1,6),false),((4,6),false),((5,6),false)] [29,56,28,24,25,5,32,33,57,30,19,58,31,11,10,51]⟩,
⟨60,.derived [((0,2),true),((0,5),true),((0,4),true),((4,5),true)] [33,32,30,17,18,38]⟩,
⟨61,.derived [((0,3),false),((0,2),false),((1,6),true),((3,6),true)] [29,34,9,1,2,6,47]⟩,
⟨62,.derived [((4,6),false),((5,6),false)] [28,56,59,34,14,15,32,33,60,61,31,20,21,41]⟩,
⟨63,.derived [((0,3),true),((0,5),true),((0,4),true),((4,5),true)] [33,32,31,20,21,41]⟩,
⟨64,.derived [((0,5),true),((0,4),true),((0,2),false),((4,5),true),((5,6),false)] [33,25,34,63,12,61]⟩
]
def entries4 : List (ProofEntry 7) := [
⟨65,.derived [((0,3),false),((0,5),false),((0,2),false)] [29,8,4,1,2,11,6,46]⟩,
⟨66,.derived [((0,4),true),((0,2),false),((4,5),true),((5,6),false)] [62,32,64,15,34,65,31,20,22,42]⟩,
⟨67,.derived [((0,2),false),((4,5),true),((5,6),false)] [29,62,1,66,3,7,57,25,34,49,9]⟩,
⟨68,.derived [((0,3),true),((0,5),true),((0,2),true)] [30,33,18,31,21,16,36]⟩,
⟨69,.derived [((1,6),true),((0,4),false),((0,2),true),((5,6),false)] [29,3,62,34,15,68,2,12,10,52]⟩,
⟨70,.derived [((0,3),false),((1,5),true),((0,4),false),((4,5),true)] [29,33,3,2,10,11,51]⟩,
⟨71,.derived [((0,4),false),((4,5),true),((5,6),false)] [29,67,30,69,25,5,19,70,31,22,58]⟩,
⟨72,.derived [((4,5),true),((5,6),false)] [62,67,30,71,32,60,17,15,39,34,19]⟩,
⟨73,.derived [((0,2),true),((0,6),true),((0,4),true),((4,6),true)] [34,32,30,17,19,39]⟩,
⟨74,.derived [((0,4),true),((5,6),false)] [72,62,32,23,33,15,34,73,65,31,22,20,42]⟩,
⟨75,.derived [((5,6),false)] [29,62,72,74,3,13,33,25,34,69,9,1,7,49]⟩,
⟨76,.derived [((0,2),false),((1,6),true),((0,4),false)] [29,34,14,3,1,7,9,49]⟩,
⟨77,.derived [((0,3),false),((1,6),true),((0,4),false)] [29,34,14,3,2,12,10,52]⟩,
⟨78,.derived [((1,6),true),((0,4),false)] [29,75,3,34,14,76,77,68,4,13,54]⟩,
⟨79,.derived [((1,3),false),((0,2),true),((1,6),false)] [29,30,19,5,22,58]⟩,
⟨80,.derived [((0,5),false),((0,3),false),((0,4),false)] [29,4,13,70]⟩
]
def entries5 : List (ProofEntry 7) := [
⟨81,.derived [((0,2),true),((0,4),false)] [29,75,78,5,30,19,79,31,80,33,40,18]⟩,
⟨82,.derived [((0,3),false),((0,4),false)] [29,81,7,1,3,2,10,6,45]⟩,
⟨83,.derived [((0,5),true),((0,4),false)] [29,75,78,82,31,22,5,33,43,21]⟩,
⟨84,.derived [((0,4),false)] [29,3,81,83,4,13,57]⟩,
⟨85,.derived [((1,4),true)] [84,32]⟩,
⟨86,.derived [((0,6),true),((0,3),true)] [85,84,31,20,34,24,22,42]⟩,
⟨87,.derived [((0,2),false),((0,5),false),((0,6),false)] [29,75,4,5,1,9,8,50]⟩,
⟨88,.derived [((0,2),true),((0,3),true)] [85,84,31,20,30,17,16,35]⟩,
⟨89,.derived [((0,3),true)] [84,85,86,88,87,33,63,23]⟩,
⟨90,.derived [((1,3),false)] [89,29,2]⟩,
⟨91,.derived [((0,5),true),((0,2),true)] [84,85,33,60,23]⟩,
⟨92,.derived [((3,6),true),((1,6),true)] [90,75,89,29,61,91,4,11,53]⟩,
⟨93,.derived [((0,6),false)] [29,89,5,12,92]⟩,
⟨94,.derived [((1,6),true)] [93,34]⟩,
⟨95,.derived [((4,6),false)] [94,85,24]⟩,
⟨96,.derived [((0,2),true)] [95,84,93,73]⟩
]
def entries6 : List (ProofEntry 7) := [
⟨97,.derived [((0,5),false)] [96,89,65]⟩,
⟨98,.derived [((1,5),true)] [97,33]⟩,
⟨99,.derived [((4,5),true)] [97,84,93,95,75,44]⟩,
⟨100,.derived [] [98,99,85,23]⟩
]
def tree : ProofTree 7 := (.split 49 (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2))) (.split 81 (.split 65 (.bucket entries3) (.bucket entries4)) (.split 97 (.bucket entries5) (.bucket entries6))))
end ExtraMinH59Seed07
end Erdos23SwitchSat
