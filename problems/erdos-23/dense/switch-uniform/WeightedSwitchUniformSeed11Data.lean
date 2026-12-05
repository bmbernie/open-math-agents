import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH58Seed08
def weights : List ℕ := [4,4,3,2,2]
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
⟨10,.initial (.triangle 2 3 4)⟩,
⟨11,.initial (.switch [0,1] [(0,1)])⟩,
⟨12,.initial (.switch [0,1,2] [(0,2),(1,2)])⟩,
⟨13,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨14,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩,
⟨15,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨16,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩
]
def entries1 : List (Entry 5) := [
⟨17,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨18,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨19,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩,
⟨20,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨21,.derived ⟨4503702706585604,0⟩ [.unit 11 1 true,.unit 15 3 true,.unit 16 4 true,.unit 2 19 false,.unit 3 20 false,.conflict 20]⟩,
⟨22,.derived ⟨4503702706585600,0⟩ [.unit 11 1 true,.unit 21 2 true,.unit 1 18 false,.unit 18 19 true,.unit 19 20 true,.unit 2 3 false,.unit 3 4 false,.conflict 17]⟩,
⟨23,.derived ⟨4503668346847236,0⟩ [.unit 11 1 true,.unit 22 35 true,.unit 12 18 true,.unit 16 4 true,.unit 7 19 false,.unit 3 20 false,.conflict 20]⟩,
⟨24,.derived ⟨4503668346847232,0⟩ [.unit 11 1 true,.unit 22 35 true,.unit 23 2 true,.unit 1 18 false,.unit 4 3 false,.unit 19 20 true,.unit 17 4 true,.conflict 3]⟩,
⟨25,.derived ⟨68719476736,4⟩ [.unit 11 1 true,.unit 24 52 true,.unit 1 18 false,.unit 19 20 true,.unit 9 19 false,.unit 13 3 true,.unit 18 35 true,.conflict 4]⟩,
⟨26,.derived ⟨68719476736,0⟩ [.unit 24 52 true,.unit 25 2 false,.unit 12 18 true,.unit 16 4 true,.unit 6 3 false,.unit 13 19 true,.unit 15 35 true,.conflict 7]⟩,
⟨27,.derived ⟨4,4503599627370496⟩ [.unit 26 36 true,.unit 12 18 true,.unit 8 20 false,.unit 14 4 true,.unit 10 35 false,.unit 6 3 false,.conflict 15]⟩,
⟨28,.derived ⟨4,0⟩ [.unit 26 36 true,.unit 11 1 true,.unit 12 18 true,.unit 8 20 false,.unit 27 52 false,.unit 20 19 true,.unit 7 35 false,.unit 2 3 false,.conflict 15]⟩,
⟨29,.derived ⟨0,262144⟩ [.unit 28 2 true,.unit 11 1 true,.conflict 1]⟩,
⟨30,.derived ⟨0,16⟩ [.unit 28 2 true,.unit 26 36 true,.conflict 5]⟩,
⟨31,.derived ⟨1048576,0⟩ [.unit 30 4 false,.conflict 14]⟩,
⟨32,.derived ⟨0,8⟩ [.unit 11 1 true,.unit 28 2 true,.unit 29 18 false,.unit 2 19 false,.unit 4 35 false,.conflict 18]⟩
]
def entries2 : List (Entry 5) := [
⟨33,.derived ⟨524288,0⟩ [.unit 32 3 false,.conflict 13]⟩,
⟨34,.derived ⟨4503599627370496,0⟩ [.unit 32 3 false,.unit 30 4 false,.conflict 17]⟩,
⟨35,.derived ⟨0,0⟩ [.unit 33 19 true,.unit 34 52 true,.unit 31 20 true,.conflict 9]⟩
]
def tree : Tree 5 := (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2)))
theorem checked0 : entries0.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 8) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 8) = true := by decide +kernel
end UniformD9FiveH58Seed08
end Erdos23SwitchSat
