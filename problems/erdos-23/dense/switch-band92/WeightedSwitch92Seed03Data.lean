import WeightedSwitchStatic

namespace Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace m92Weak7_007
def weights : List ℕ := [6,4]
def gain (i : Fin 2) : ℕ := weights.get i
def entries0 : List (ProofEntry 2) := [
⟨1,.initial (.switch [0,1] [])⟩,
⟨2,.derived [] [1]⟩
]
def tree : ProofTree 2 := (.bucket entries0)
end m92Weak7_007
end Erdos23SwitchSat
