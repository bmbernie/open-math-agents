import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak6_015
def weights : List ℕ := [5,2,2,2,2]
def gain (i : Fin 5) : ℕ := weights.get i
def entries0 : List (ProofEntry 5) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 2 3)⟩,
⟨5,.initial (.triangle 0 2 4)⟩,
⟨6,.initial (.triangle 0 3 4)⟩,
⟨7,.initial (.switch [0,1] [(0,1)])⟩,
⟨8,.initial (.switch [0,2] [(0,2)])⟩,
⟨9,.initial (.switch [0,3] [(0,3)])⟩,
⟨10,.initial (.switch [0,4] [(0,4)])⟩,
⟨11,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨12,.derived [((1,2),false)] [8,7,1]⟩,
⟨13,.derived [((1,3),false)] [9,7,2]⟩,
⟨14,.derived [((2,3),false)] [9,8,4]⟩,
⟨15,.derived [((1,4),false)] [10,7,3]⟩,
⟨16,.derived [((2,4),false)] [10,8,5]⟩
]
def entries1 : List (ProofEntry 5) := [
⟨17,.derived [((3,4),false)] [10,9,6]⟩,
⟨18,.derived [] [12,13,15,14,16,17,11]⟩
]
def tree : ProofTree 5 := (.split 17 (.bucket entries0) (.bucket entries1))
end m92Weak6_015
end Erdos23SwitchSat
