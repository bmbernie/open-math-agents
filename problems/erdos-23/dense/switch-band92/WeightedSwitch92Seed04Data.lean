import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak8_006
def weights : List ℕ := [4,4,4,4,1]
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
⟨11,.initial (.switch [0,1,2] [(0,1),(1,2)])⟩,
⟨12,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨13,.initial (.switch [0,1,3] [(0,1),(1,3)])⟩,
⟨14,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨15,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨16,.initial (.switch [0,2,3] [(0,2),(2,3)])⟩
]
def entries1 : List (ProofEntry 5) := [
⟨17,.initial (.switch [0,2,3] [(0,3),(2,3)])⟩,
⟨18,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨19,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨20,.initial (.switch [1,2,3] [(1,2),(1,3)])⟩,
⟨21,.initial (.switch [1,2,3] [(1,2),(2,3)])⟩,
⟨22,.initial (.switch [1,2,3] [(1,3),(2,3)])⟩,
⟨23,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨24,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨25,.initial (.switch [2,3,4] [(2,3),(2,4),(3,4)])⟩,
⟨26,.derived [((2,4),false),((3,4),false)] [10,16,21,1,5,8,15]⟩,
⟨27,.derived [((2,3),true),((3,4),false)] [16,17,21,22,1,6,9,15]⟩,
⟨28,.derived [((1,2),false),((3,4),false)] [27,26,7,13,14,1,6,18]⟩,
⟨29,.derived [((3,4),false)] [26,28,20,23,9]⟩,
⟨30,.derived [((1,2),true),((1,4),false),((2,3),false)] [29,11,12,3,4,19]⟩,
⟨31,.derived [((1,4),false),((2,3),false)] [30,7,8,13,1,3,18]⟩,
⟨32,.derived [((2,3),false)] [29,31,24,7,11,12,23,2,5,19]⟩
]
def entries2 : List (ProofEntry 5) := [
⟨33,.derived [((0,2),true)] [32,16]⟩,
⟨34,.derived [((1,2),true)] [32,21]⟩,
⟨35,.derived [((2,4),true)] [32,29,25]⟩,
⟨36,.derived [((0,1),false)] [33,34,1]⟩,
⟨37,.derived [((0,4),false)] [33,35,5]⟩,
⟨38,.derived [((1,4),false)] [35,34,8]⟩,
⟨39,.derived [] [37,36,38,15]⟩
]
def tree : ProofTree 5 := (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2)))
end m92Weak8_006
end Erdos23SwitchSat
