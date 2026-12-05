import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH57Seed32
def weights : List ℕ := [5,4,3,3,3]
def gain (i : Fin 5) : ℕ := weights.get i
def entries0 : List (Entry 5) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 2 3 4)⟩,
⟨5,.initial (.switch [0,1] [(0,1)])⟩,
⟨6,.initial (.switch [0,2,3] [(0,2),(2,3)])⟩,
⟨7,.initial (.switch [0,2,3] [(0,3),(2,3)])⟩,
⟨8,.initial (.switch [0,2,4] [(0,2),(2,4)])⟩,
⟨9,.initial (.switch [0,2,4] [(0,4),(2,4)])⟩,
⟨10,.initial (.switch [0,3,4] [(0,3),(3,4)])⟩,
⟨11,.initial (.switch [0,3,4] [(0,4),(3,4)])⟩,
⟨12,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨13,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨14,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨15,.derived ⟨4503599627370496,0⟩ [.unit 5 1 true,.unit 10 3 true,.unit 11 4 true,.unit 2 19 false,.unit 3 20 false,.conflict 14]⟩,
⟨16,.derived ⟨68719476736,0⟩ [.unit 5 1 true,.unit 8 2 true,.unit 9 4 true,.unit 1 18 false,.unit 3 20 false,.conflict 13]⟩
]
def entries1 : List (Entry 5) := [
⟨17,.derived ⟨0,34359738368⟩ [.unit 16 36 true,.unit 15 52 true,.conflict 4]⟩,
⟨18,.derived ⟨4,0⟩ [.unit 17 35 false,.conflict 6]⟩,
⟨19,.derived ⟨8,0⟩ [.unit 17 35 false,.conflict 7]⟩,
⟨20,.derived ⟨0,262144⟩ [.unit 18 2 true,.unit 5 1 true,.conflict 1]⟩,
⟨21,.derived ⟨0,524288⟩ [.unit 19 3 true,.unit 5 1 true,.conflict 2]⟩,
⟨22,.derived ⟨0,0⟩ [.unit 21 19 false,.unit 20 18 false,.unit 17 35 false,.conflict 12]⟩
]
def tree : Tree 5 := (.split 17 (.bucket entries0) (.bucket entries1))
theorem checked0 : entries0.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD9FiveH57Seed32
end Erdos23SwitchSat
