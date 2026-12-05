import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_001
def weights : List ℕ := [5,4,4,3,3]
def gain (i : Fin 5) : ℕ := weights.get i
def entries0 : List (ProofEntry 5) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 2 3)⟩,
⟨5,.initial (.triangle 0 2 4)⟩,
⟨6,.initial (.triangle 0 3 4)⟩,
⟨7,.initial (.triangle 1 2 3)⟩,
⟨8,.initial (.triangle 2 3 4)⟩,
⟨9,.initial (.switch [0,1,2] [(0,1),(1,2)])⟩,
⟨10,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨11,.initial (.switch [0,1,3] [(0,1),(0,3)])⟩,
⟨12,.initial (.switch [0,1,3] [(0,1),(1,3)])⟩,
⟨13,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨14,.initial (.switch [0,1,4] [(0,1),(0,4)])⟩,
⟨15,.initial (.switch [0,2,3] [(0,2),(2,3)])⟩,
⟨16,.initial (.switch [0,2,3] [(0,3),(2,3)])⟩
]
def entries1 : List (ProofEntry 5) := [
⟨17,.initial (.switch [0,2,4] [(0,2),(0,4)])⟩,
⟨18,.initial (.switch [0,2,4] [(0,2),(2,4)])⟩,
⟨19,.initial (.switch [0,2,4] [(0,4),(2,4)])⟩,
⟨20,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨21,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨22,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨23,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨24,.initial (.switch [2,3,4] [(2,3),(2,4),(3,4)])⟩,
⟨25,.derived [((2,4),false),((3,4),false)] [8,15,16,5,14,1,2,21]⟩,
⟨26,.derived [((3,4),false)] [25,18,19,6,11,1,3,22]⟩,
⟨27,.derived [((2,4),true)] [26,18,19,24,4,11,1,3,22]⟩,
⟨28,.derived [((1,3),false),((2,3),false)] [26,27,7,9,10,2,5,20]⟩,
⟨29,.derived [((2,3),false)] [26,28,12,13,23,4,3,17]⟩,
⟨30,.derived [((0,2),true)] [29,15]⟩,
⟨31,.derived [((0,3),true)] [29,16]⟩,
⟨32,.derived [((0,4),false)] [30,27,5]⟩
]
def entries2 : List (ProofEntry 5) := [
⟨33,.derived [((0,1),true)] [32,14]⟩,
⟨34,.derived [((1,3),false)] [33,31,2]⟩,
⟨35,.derived [((1,2),false)] [33,30,1]⟩,
⟨36,.derived [] [34,35,29,21]⟩
]
def tree : ProofTree 5 := (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2)))
end m92Weak9_001
end Erdos23SwitchSat
