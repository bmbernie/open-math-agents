import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH59Seed00
def weights : List ℕ := [3,3,3,3,1]
def gain (i : Fin 5) : ℕ := weights.get i
def entries0 : List (Entry 5) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 2 4)⟩,
⟨5,.initial (.triangle 0 3 4)⟩,
⟨6,.initial (.triangle 1 2 3)⟩,
⟨7,.initial (.triangle 1 2 4)⟩,
⟨8,.initial (.triangle 1 3 4)⟩,
⟨9,.initial (.triangle 2 3 4)⟩,
⟨10,.initial (.switch [0,1,2] [(0,1),(1,2)])⟩,
⟨11,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨12,.initial (.switch [0,1,3] [(0,1),(1,3)])⟩,
⟨13,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨14,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨15,.initial (.switch [0,2,3] [(0,2),(2,3)])⟩,
⟨16,.initial (.switch [0,2,3] [(0,3),(2,3)])⟩
]
def entries1 : List (Entry 5) := [
⟨17,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨18,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨19,.initial (.switch [1,2,3] [(1,2),(1,3)])⟩,
⟨20,.initial (.switch [1,2,3] [(1,2),(2,3)])⟩,
⟨21,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨22,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨23,.initial (.switch [2,3,4] [(2,3),(2,4),(3,4)])⟩,
⟨24,.derived ⟨68720001024,4503599627632640⟩ [.unit 12 1 true,.unit 13 3 true,.unit 1 2 false,.unit 5 4 false,.conflict 17]⟩,
⟨25,.derived ⟨4503668347895808,0⟩ [.unit 22 19 true,.unit 23 35 true,.unit 21 18 true,.conflict 6]⟩,
⟨26,.derived ⟨4503599628681216,0⟩ [.unit 25 36 true,.unit 22 19 true,.unit 10 1 true,.unit 11 2 true,.unit 2 3 false,.unit 4 4 false,.conflict 18]⟩,
⟨27,.derived ⟨4503599628419072,0⟩ [.unit 22 19 true,.unit 25 36 true,.unit 26 18 true,.unit 6 35 false,.unit 15 2 true,.unit 1 1 false,.unit 4 4 false,.conflict 14]⟩,
⟨28,.derived ⟨4503599627370496,34360262656⟩ [.unit 27 20 true,.unit 6 18 false,.unit 10 1 true,.unit 3 4 false,.unit 2 3 false,.conflict 18]⟩,
⟨29,.derived ⟨4503668346847232,0⟩ [.unit 27 20 true,.unit 23 35 true,.unit 28 19 false,.unit 12 1 true,.unit 19 18 true,.unit 1 2 false,.unit 3 4 false,.conflict 17]⟩,
⟨30,.derived ⟨68720525312,4503599627370496⟩ [.unit 21 18 true,.unit 24 19 true,.unit 6 35 false,.unit 15 2 true,.unit 16 3 true,.unit 1 1 false,.unit 5 4 false,.conflict 14]⟩,
⟨31,.derived ⟨4503599627370496,0⟩ [.unit 27 20 true,.unit 29 36 true,.unit 7 18 false,.unit 19 19 true,.unit 20 35 true,.conflict 28]⟩,
⟨32,.derived ⟨0,1048576⟩ [.unit 31 52 true,.unit 8 19 false,.unit 19 18 true,.unit 7 36 false,.conflict 24]⟩
]
def entries2 : List (Entry 5) := [
⟨33,.derived ⟨68719476736,0⟩ [.unit 32 20 false,.unit 31 52 true,.conflict 30]⟩,
⟨34,.derived ⟨0,34359738368⟩ [.unit 33 36 true,.unit 31 52 true,.conflict 9]⟩,
⟨35,.derived ⟨4,0⟩ [.unit 34 35 false,.conflict 15]⟩,
⟨36,.derived ⟨262144,0⟩ [.unit 34 35 false,.conflict 20]⟩,
⟨37,.derived ⟨0,2⟩ [.unit 35 2 true,.unit 36 18 true,.conflict 1]⟩,
⟨38,.derived ⟨0,16⟩ [.unit 35 2 true,.unit 33 36 true,.conflict 4]⟩,
⟨39,.derived ⟨0,0⟩ [.unit 38 4 false,.unit 37 1 false,.unit 32 20 false,.conflict 14]⟩
]
def tree : Tree 5 := (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2)))
theorem checked0 : entries0.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 7) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 7) = true := by decide +kernel
end UniformD9FiveH59Seed00
end Erdos23SwitchSat
