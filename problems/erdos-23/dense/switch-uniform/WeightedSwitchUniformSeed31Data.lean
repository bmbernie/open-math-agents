import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH59Seed03
def weights : List ℕ := [4,3,2,2,2]
def gain (i : Fin 5) : ℕ := weights.get i
def entries0 : List (Entry 5) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 2 3)⟩,
⟨5,.initial (.triangle 0 2 4)⟩,
⟨6,.initial (.triangle 0 3 4)⟩,
⟨7,.initial (.triangle 1 2 3)⟩,
⟨8,.initial (.triangle 1 2 4)⟩,
⟨9,.initial (.triangle 1 3 4)⟩,
⟨10,.initial (.switch [0,1] [(0,1)])⟩,
⟨11,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨12,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨13,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩,
⟨14,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨15,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨16,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩
]
def entries1 : List (Entry 5) := [
⟨17,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨18,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨19,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨20,.derived ⟨0,12⟩ [.unit 10 1 true,.unit 2 19 false,.unit 1 18 false,.unit 4 35 false,.conflict 17]⟩,
⟨21,.derived ⟨4,1048576⟩ [.unit 10 1 true,.unit 3 4 false,.unit 11 18 true,.unit 15 36 true,.conflict 8]⟩,
⟨22,.derived ⟨0,1048576⟩ [.unit 10 1 true,.unit 3 4 false,.unit 21 2 true,.unit 20 3 false,.unit 12 19 true,.unit 16 52 true,.conflict 9]⟩,
⟨23,.derived ⟨16,0⟩ [.unit 22 20 false,.conflict 13]⟩,
⟨24,.derived ⟨12,0⟩ [.unit 12 19 true,.unit 11 18 true,.unit 14 35 true,.conflict 7]⟩,
⟨25,.derived ⟨0,4⟩ [.unit 10 1 true,.unit 23 4 true,.unit 22 20 false,.unit 1 18 false,.unit 5 36 false,.conflict 18]⟩,
⟨26,.derived ⟨8,0⟩ [.unit 25 2 false,.conflict 24]⟩,
⟨27,.derived ⟨0,524288⟩ [.unit 26 3 true,.unit 10 1 true,.conflict 2]⟩,
⟨28,.derived ⟨0,4503599627370496⟩ [.unit 26 3 true,.unit 23 4 true,.conflict 6]⟩,
⟨29,.derived ⟨0,0⟩ [.unit 27 19 false,.unit 28 52 false,.unit 22 20 false,.conflict 19]⟩
]
def tree : Tree 5 := (.split 17 (.bucket entries0) (.bucket entries1))
theorem checked0 : entries0.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 7) = true := by decide +kernel
end UniformD91AllH59Seed03
end Erdos23SwitchSat
