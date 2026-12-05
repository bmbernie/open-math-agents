import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD91AllH60Seed04
def weights : List ℕ := [3,3,2,2,2,1]
def gain (i : Fin 6) : ℕ := weights.get i
def entries0 : List (Entry 6) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 3 4)⟩,
⟨6,.initial (.triangle 0 3 5)⟩,
⟨7,.initial (.triangle 0 4 5)⟩,
⟨8,.initial (.triangle 1 3 4)⟩,
⟨9,.initial (.triangle 1 3 5)⟩,
⟨10,.initial (.triangle 1 4 5)⟩,
⟨11,.initial (.triangle 2 3 5)⟩,
⟨12,.initial (.triangle 2 4 5)⟩,
⟨13,.initial (.triangle 3 4 5)⟩,
⟨14,.initial (.switch [0,1] [(0,1)])⟩,
⟨15,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨16,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩
]
def entries1 : List (Entry 6) := [
⟨17,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨18,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨19,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨20,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨21,.initial (.switch [1,2,5] [(1,2),(1,5),(2,5)])⟩,
⟨22,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨23,.initial (.switch [1,3,5] [(1,3),(1,5),(3,5)])⟩,
⟨24,.initial (.switch [1,4,5] [(1,4),(1,5),(4,5)])⟩,
⟨25,.initial (.switch [2,3,4] [(2,3),(2,4),(3,4)])⟩,
⟨26,.derived ⟨0,590304817695399346176⟩ [.unit 13 52 false,.unit 11 35 false,.unit 12 36 false,.conflict 25]⟩,
⟨27,.derived ⟨0,590304817557962489856⟩ [.unit 13 52 false,.unit 9 19 false,.unit 10 20 false,.conflict 22]⟩,
⟨28,.derived ⟨0,590304817557960392704⟩ [.unit 14 1 true,.unit 13 52 false,.unit 26 37 false,.unit 27 21 false,.unit 21 18 true,.unit 1 2 false,.unit 17 5 true,.unit 6 3 false,.unit 7 4 false,.conflict 18]⟩,
⟨29,.derived ⟨4503599627370504,590295810358705651712⟩ [.unit 28 53 false,.unit 18 4 true,.unit 19 5 true,.conflict 7]⟩,
⟨30,.derived ⟨4503599627370496,590295810358705651712⟩ [.unit 14 1 true,.unit 28 53 false,.unit 29 3 true,.unit 2 19 false,.unit 22 20 true,.unit 23 21 true,.conflict 10]⟩,
⟨31,.derived ⟨0,590295810358705651720⟩ [.unit 14 1 true,.unit 30 52 true,.unit 28 53 false,.unit 2 19 false,.unit 5 4 false,.unit 23 21 true,.unit 16 20 true,.conflict 10]⟩,
⟨32,.derived ⟨0,590295810358705651712⟩ [.unit 28 53 false,.unit 30 52 true,.unit 31 3 false,.unit 15 19 true,.unit 19 5 true,.unit 8 20 false,.unit 7 4 false,.conflict 16]⟩
]
def entries2 : List (Entry 6) := [
⟨33,.derived ⟨9007199254741000,4503599627370496⟩ [.unit 14 1 true,.unit 32 69 false,.unit 15 19 true,.unit 19 5 true,.unit 8 20 false,.unit 4 21 false,.conflict 24]⟩,
⟨34,.derived ⟨9007199254740992,4503599627370496⟩ [.unit 14 1 true,.unit 32 69 false,.unit 33 3 true,.unit 2 19 false,.unit 5 4 false,.unit 23 21 true,.unit 20 5 true,.conflict 4]⟩,
⟨35,.derived ⟨9007199255265280,0⟩ [.unit 14 1 true,.unit 32 69 false,.unit 34 52 false,.unit 22 20 true,.unit 23 21 true,.unit 3 4 false,.unit 4 5 false,.conflict 20]⟩,
⟨36,.derived ⟨9007199254740992,0⟩ [.unit 14 1 true,.unit 32 69 false,.unit 34 52 false,.unit 35 19 true,.unit 2 3 false,.unit 18 4 true,.unit 19 5 true,.unit 3 20 false,.unit 4 21 false,.conflict 24]⟩,
⟨37,.derived ⟨4503599627370504,0⟩ [.unit 36 53 true,.unit 14 1 true,.unit 32 69 false,.unit 15 19 true,.unit 18 4 true,.unit 9 21 false,.unit 3 20 false,.conflict 24]⟩,
⟨38,.derived ⟨4503599627370496,0⟩ [.unit 36 53 true,.unit 32 69 false,.unit 14 1 true,.unit 37 3 true,.unit 2 19 false,.unit 6 5 false,.unit 22 20 true,.unit 20 4 true,.conflict 3]⟩,
⟨39,.derived ⟨0,8⟩ [.unit 36 53 true,.unit 38 52 true,.unit 32 69 false,.unit 6 5 false,.unit 5 4 false,.conflict 20]⟩,
⟨40,.derived ⟨524288,0⟩ [.unit 39 3 false,.conflict 15]⟩,
⟨41,.derived ⟨0,1048576⟩ [.unit 40 19 true,.unit 38 52 true,.conflict 8]⟩,
⟨42,.derived ⟨0,2097152⟩ [.unit 40 19 true,.unit 36 53 true,.conflict 9]⟩,
⟨43,.derived ⟨0,0⟩ [.unit 41 20 false,.unit 42 21 false,.unit 32 69 false,.conflict 24]⟩
]
def tree : Tree 6 := (.split 17 (.bucket entries0) (.split 33 (.bucket entries1) (.bucket entries2)))
theorem checked0 : entries0.all (tree.checkEntry gain 6) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 6) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 6) = true := by decide +kernel
end UniformD91AllH60Seed04
end Erdos23SwitchSat
