import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak9_000
def weights : List ℕ := [6,5,3]
def gain (i : Fin 3) : ℕ := weights.get i
def entries0 : List (ProofEntry 3) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.switch [0,1] [(0,1)])⟩,
⟨3,.initial (.switch [0,1,2] [(0,2)])⟩,
⟨4,.initial (.switch [0,1,2] [(1,2)])⟩,
⟨5,.derived [((1,2),false)] [3,2,1]⟩,
⟨6,.derived [] [5,4]⟩
]
def tree : ProofTree 3 := (.bucket entries0)
end m92Weak9_000
end Erdos23SwitchSat
