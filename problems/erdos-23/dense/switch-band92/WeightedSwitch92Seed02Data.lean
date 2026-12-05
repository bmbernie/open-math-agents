import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak6_016
def weights : List ℕ := [4,4,2,2,1]
def gain (i : Fin 5) : ℕ := weights.get i
def entries0 : List (ProofEntry 5) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 2 3)⟩,
⟨5,.initial (.triangle 0 2 4)⟩,
⟨6,.initial (.triangle 0 3 4)⟩,
⟨7,.initial (.triangle 1 2 3)⟩,
⟨8,.initial (.triangle 1 2 4)⟩,
⟨9,.initial (.triangle 1 3 4)⟩,
⟨10,.initial (.triangle 2 3 4)⟩,
⟨11,.initial (.switch [0,1] [(0,1)])⟩,
⟨12,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨13,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨14,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩,
⟨15,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨16,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩
]
def entries1 : List (ProofEntry 5) := [
⟨17,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨18,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨19,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨20,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨21,.derived [((1,4),false),((2,4),false),((3,4),false)] [10,8,9,18]⟩,
⟨22,.derived [((2,4),false),((3,4),false)] [10,21,14,5,6,15]⟩,
⟨23,.derived [((1,4),true),((2,3),true),((3,4),false)] [11,22,14,19,6,1,15]⟩,
⟨24,.derived [((2,3),true),((3,4),false)] [11,22,23,9,3,18,16,1]⟩,
⟨25,.derived [((1,4),false),((3,4),false)] [11,24,22,9,3,13,16,4]⟩,
⟨26,.derived [((3,4),false)] [22,24,25,14,19,6,7,13]⟩,
⟨27,.derived [((1,4),true),((2,3),false),((2,4),true)] [26,19,20,7]⟩,
⟨28,.derived [((2,3),false),((2,4),true)] [26,11,27,3,16,17,4]⟩,
⟨29,.derived [((0,4),true),((2,4),true)] [26,11,28,16,17,1,2,18]⟩,
⟨30,.derived [((2,4),true)] [26,11,28,29,3,19,20,1,2,15]⟩,
⟨31,.derived [((1,4),true),((2,3),true)] [26,30,11,14,20,5,2,15]⟩,
⟨32,.derived [((2,3),true)] [30,26,11,31,8,3,18,17,2]⟩
]
def entries2 : List (ProofEntry 5) := [
⟨33,.derived [((1,4),false)] [30,11,26,32,8,3,12,17,4]⟩,
⟨34,.derived [((0,4),true)] [33,14]⟩,
⟨35,.derived [((1,3),true)] [33,26,20]⟩,
⟨36,.derived [((0,2),false)] [34,30,5]⟩,
⟨37,.derived [((1,2),false)] [35,32,7]⟩,
⟨38,.derived [] [36,37,12]⟩
]
def tree : ProofTree 5 := (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2)))
end m92Weak6_016
end Erdos23SwitchSat
