import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH58Seed08
def weights : List ℕ := [6,3,2,2,2]
def gain (i : Fin 5) : ℕ := weights.get i
def entries0 : List (Entry 5) := [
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
⟨12,.derived ⟨0,262144⟩ [.unit 8 2 true,.unit 7 1 true,.conflict 1]⟩,
⟨13,.derived ⟨0,524288⟩ [.unit 9 3 true,.unit 7 1 true,.conflict 2]⟩,
⟨14,.derived ⟨0,34359738368⟩ [.unit 9 3 true,.unit 8 2 true,.conflict 4]⟩,
⟨15,.derived ⟨0,1048576⟩ [.unit 10 4 true,.unit 7 1 true,.conflict 3]⟩,
⟨16,.derived ⟨0,68719476736⟩ [.unit 10 4 true,.unit 8 2 true,.conflict 5]⟩
]
def entries1 : List (Entry 5) := [
⟨17,.derived ⟨0,4503599627370496⟩ [.unit 10 4 true,.unit 9 3 true,.conflict 6]⟩,
⟨18,.derived ⟨0,0⟩ [.unit 12 18 false,.unit 13 19 false,.unit 15 20 false,.unit 14 35 false,.unit 16 36 false,.unit 17 52 false,.conflict 11]⟩
]
def tree : Tree 5 := (.split 17 (.bucket entries0) (.bucket entries1))
theorem checked0 : entries0.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 8) = true := by decide +kernel
end UniformD91AllH58Seed08
end Erdos23SwitchSat
