import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH57Seed10
def weights : List ℕ := [5,5,3]
def gain (i : Fin 3) : ℕ := weights.get i
def entries0 : List (Entry 3) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.switch [0,1] [(0,1)])⟩,
⟨3,.initial (.switch [0,1,2] [(0,2)])⟩,
⟨4,.initial (.switch [0,1,2] [(1,2)])⟩,
⟨5,.derived ⟨0,262144⟩ [.unit 3 2 true,.unit 2 1 true,.conflict 1]⟩,
⟨6,.derived ⟨0,0⟩ [.unit 5 18 false,.conflict 4]⟩
]
def tree : Tree 3 := (.bucket entries0)
theorem checked0 : entries0.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD91AllH57Seed10
end Erdos23SwitchSat
