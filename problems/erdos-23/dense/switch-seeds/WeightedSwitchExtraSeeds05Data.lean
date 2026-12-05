import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace ExtraMinH57Seed05
def weights : List ℕ := [6,4,2,2,1,1,1]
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
⟨26,.initial (.triangle 2 4 6)⟩,
⟨27,.initial (.triangle 3 4 6)⟩,
⟨28,.initial (.triangle 3 5 6)⟩,
⟨29,.initial (.switch [0,1] [(0,1)])⟩,
⟨30,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨31,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨32,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩
]
def entries2 : List (ProofEntry 7) := [
⟨33,.initial (.switch [0,1,5] [(0,5),(1,5)])⟩,
⟨34,.initial (.switch [0,1,6] [(0,6),(1,6)])⟩,
⟨35,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨36,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨37,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨38,.initial (.switch [0,2,6] [(0,2),(0,6),(2,6)])⟩,
⟨39,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨40,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨41,.initial (.switch [0,3,6] [(0,3),(0,6),(3,6)])⟩,
⟨42,.initial (.switch [0,4,5,6] [(0,4),(0,5),(0,6),(4,5),(4,6),(5,6)])⟩,
⟨43,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨44,.initial (.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨45,.initial (.switch [1,2,3,6] [(1,2),(1,3),(1,6),(2,3),(2,6),(3,6)])⟩,
⟨46,.initial (.switch [1,2,4,5,6] [(1,2),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(4,5),(4,6),(5,6)])⟩,
⟨47,.initial (.switch [1,3,4,5,6] [(1,3),(1,4),(1,5),(1,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)])⟩,
⟨48,.derived [((0,6),false),((3,6),false),((4,6),false)] [27,12,14,39]⟩
]
def entries3 : List (ProofEntry 7) := [
⟨49,.derived [((0,2),false),((0,3),false),((1,4),true)] [29,2,32,10,1,7,6,43]⟩,
⟨50,.derived [((1,6),false),((3,6),true),((4,6),false)] [29,24,5,41,49,30,38,19]⟩,
⟨51,.derived [((2,6),false),((0,6),false),((4,6),false)] [14,26,9,36]⟩,
⟨52,.derived [((0,2),true),((0,4),true)] [32,30,36,17]⟩,
⟨53,.derived [((0,3),false),((0,2),false),((2,6),true),((1,6),true),((3,6),true)] [29,1,2,6,45]⟩,
⟨54,.derived [((3,6),true),((4,6),false)] [50,34,14,32,51,52,53,31,39,20]⟩,
⟨55,.derived [((0,3),true),((0,5),true)] [33,31,40,21]⟩,
⟨56,.derived [((0,2),false),((0,3),false),((0,6),false),((3,6),true)] [29,5,9,53]⟩,
⟨57,.derived [((0,6),false),((3,6),true),((5,6),false)] [15,33,55,56,30,37,18]⟩,
⟨58,.derived [((0,2),true),((0,6),true)] [34,30,38,19]⟩,
⟨59,.derived [((3,6),true),((5,6),false)] [29,57,34,41,25,2,33,11,58,1,8,6,44]⟩,
⟨60,.derived [((0,6),true),((5,6),false)] [29,59,28,34,58,22,25,1,31,33,6,8,44]⟩,
⟨61,.derived [((3,6),false),((5,6),false)] [28,60,12,15,40]⟩,
⟨62,.derived [((5,6),false)] [59,61]⟩,
⟨63,.derived [((0,4),true),((0,3),true)] [31,32,39,20]⟩,
⟨64,.derived [((0,2),false),((0,4),false),((0,5),false),((4,6),true),((0,6),false)] [29,62,13,3,4,5,1,9,8,7,46]⟩
]
def entries4 : List (ProofEntry 7) := [
⟨65,.derived [((0,6),false),((3,6),false)] [12,48,31,55,63,64,30,35,16]⟩,
⟨66,.derived [((0,5),false),((3,6),false)] [29,65,58,34,22,31,6,1,4,11,8,44]⟩,
⟨67,.derived [((3,6),false)] [29,62,65,34,58,22,31,49,24,3,66,33,42,23]⟩,
⟨68,.derived [((4,6),false)] [67,54]⟩,
⟨69,.derived [((0,2),false),((0,5),true),((0,3),false)] [67,29,62,68,33,56,49,3,23,42]⟩,
⟨70,.derived [((0,5),true),((0,3),false)] [33,69,30,37,18]⟩,
⟨71,.derived [((0,2),true),((0,3),false)] [29,62,68,67,70,11,4,2,52,58,3,10,13,5,47]⟩,
⟨72,.derived [((0,3),false)] [29,2,70,4,11,71,1,6,8,44]⟩,
⟨73,.derived [((1,3),true)] [72,31]⟩,
⟨74,.derived [((0,6),true)] [72,67,41]⟩,
⟨75,.derived [((0,5),true)] [72,55]⟩,
⟨76,.derived [((0,4),true)] [72,63]⟩,
⟨77,.derived [((0,2),false)] [76,75,68,74,64]⟩,
⟨78,.derived [((1,2),true)] [77,30]⟩,
⟨79,.derived [((2,3),true)] [77,72,35]⟩,
⟨80,.derived [] [79,78,73,16]⟩
]
def tree : ProofTree 7 := (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.split 65 (.bucket entries3) (.bucket entries4))))
end ExtraMinH57Seed05
end Erdos23SwitchSat
