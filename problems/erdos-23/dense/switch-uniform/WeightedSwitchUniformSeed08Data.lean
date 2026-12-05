import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH57Seed40
def weights : List ℕ := [6,3,3,2,2,1]
def gain (i : Fin 6) : ℕ := weights.get i
def entries0 : List (Entry 6) := [
⟨1,.initial (.triangle 0 1 2)⟩,
⟨2,.initial (.triangle 0 1 3)⟩,
⟨3,.initial (.triangle 0 1 4)⟩,
⟨4,.initial (.triangle 0 1 5)⟩,
⟨5,.initial (.triangle 0 2 3)⟩,
⟨6,.initial (.triangle 0 2 4)⟩,
⟨7,.initial (.triangle 0 2 5)⟩,
⟨8,.initial (.triangle 0 3 4)⟩,
⟨9,.initial (.triangle 0 3 5)⟩,
⟨10,.initial (.triangle 0 4 5)⟩,
⟨11,.initial (.triangle 1 3 4)⟩,
⟨12,.initial (.triangle 1 3 5)⟩,
⟨13,.initial (.triangle 1 4 5)⟩,
⟨14,.initial (.triangle 2 3 5)⟩,
⟨15,.initial (.triangle 2 4 5)⟩,
⟨16,.initial (.triangle 3 4 5)⟩
]
def entries1 : List (Entry 6) := [
⟨17,.initial (.switch [0,1] [(0,1)])⟩,
⟨18,.initial (.switch [0,2] [(0,2)])⟩,
⟨19,.initial (.switch [0,1,3] [(0,3),(1,3)])⟩,
⟨20,.initial (.switch [0,1,4] [(0,4),(1,4)])⟩,
⟨21,.initial (.switch [0,2,3] [(0,3),(2,3)])⟩,
⟨22,.initial (.switch [0,2,4] [(0,4),(2,4)])⟩,
⟨23,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨24,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨25,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨26,.initial (.switch [0,1,2,5] [(0,5),(1,2),(1,5),(2,5)])⟩,
⟨27,.initial (.switch [1,2,3,4] [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)])⟩,
⟨28,.initial (.switch [1,2,3,5] [(1,2),(1,3),(1,5),(2,3),(2,5),(3,5)])⟩,
⟨29,.initial (.switch [1,2,4,5] [(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)])⟩,
⟨30,.derived ⟨0,262144⟩ [.unit 18 2 true,.unit 17 1 true,.conflict 1]⟩,
⟨31,.derived ⟨137441050656,0⟩ [.unit 30 18 false,.conflict 26]⟩,
⟨32,.derived ⟨4503702708158464,0⟩ [.unit 30 18 false,.conflict 27]⟩
]
def entries2 : List (Entry 6) := [
⟨33,.derived ⟨9007371056054272,0⟩ [.unit 30 18 false,.conflict 28]⟩,
⟨34,.derived ⟨590295810564867227648,0⟩ [.unit 30 18 false,.conflict 29]⟩,
⟨35,.derived ⟨0,590304817695399346176⟩ [.unit 17 1 true,.unit 16 52 false,.unit 14 35 false,.unit 15 36 false,.unit 21 3 true,.unit 22 4 true,.unit 2 19 false,.unit 3 20 false,.conflict 32]⟩,
⟨36,.derived ⟨68719476736,590304817557960392704⟩ [.unit 17 1 true,.unit 18 2 true,.unit 35 37 false,.unit 16 52 false,.unit 22 4 true,.unit 3 20 false,.unit 10 5 false,.unit 31 21 true,.unit 12 19 false,.unit 19 3 true,.unit 32 35 true,.conflict 5]⟩,
⟨37,.derived ⟨0,590304817557960392704⟩ [.unit 18 2 true,.unit 16 52 false,.unit 35 37 false,.unit 36 36 true,.unit 6 4 false,.unit 20 20 true,.unit 23 3 true,.unit 13 21 false,.unit 9 5 false,.conflict 31]⟩,
⟨38,.derived ⟨4503599627370496,590295810358705651728⟩ [.unit 17 1 true,.unit 18 2 true,.unit 37 53 false,.unit 3 20 false,.unit 6 36 false,.unit 10 5 false,.unit 24 3 true,.unit 2 19 false,.unit 5 35 false,.conflict 32]⟩,
⟨39,.derived ⟨40,0⟩ [.unit 21 35 true,.unit 19 19 true,.unit 24 53 true,.unit 12 21 false,.unit 14 37 false,.conflict 31]⟩,
⟨40,.derived ⟨590295810358705651712,48⟩ [.unit 17 1 true,.unit 18 2 true,.unit 6 36 false,.unit 3 20 false,.unit 4 21 false,.unit 7 37 false,.conflict 34]⟩,
⟨41,.derived ⟨590295810358705651712,16⟩ [.unit 17 1 true,.unit 18 2 true,.unit 3 20 false,.unit 6 36 false,.unit 40 5 false,.unit 39 3 true,.unit 2 19 false,.unit 5 35 false,.unit 8 52 false,.conflict 32]⟩,
⟨42,.derived ⟨0,16⟩ [.unit 18 2 true,.unit 6 36 false,.unit 41 69 true,.unit 36 53 false,.unit 10 5 false,.unit 38 52 true,.unit 24 3 true,.conflict 8]⟩,
⟨43,.derived ⟨1048576,0⟩ [.unit 42 4 false,.conflict 20]⟩,
⟨44,.derived ⟨68719476736,0⟩ [.unit 42 4 false,.conflict 22]⟩,
⟨45,.derived ⟨32,0⟩ [.unit 42 4 false,.unit 43 20 true,.unit 44 36 true,.unit 25 69 true,.unit 13 21 false,.unit 15 37 false,.conflict 31]⟩,
⟨46,.derived ⟨0,2097152⟩ [.unit 45 5 true,.unit 17 1 true,.conflict 4]⟩,
⟨47,.derived ⟨0,137438953472⟩ [.unit 45 5 true,.unit 18 2 true,.conflict 7]⟩,
⟨48,.derived ⟨0,8⟩ [.unit 17 1 true,.unit 18 2 true,.unit 45 5 true,.unit 47 37 false,.unit 46 21 false,.unit 2 19 false,.unit 5 35 false,.unit 9 53 false,.conflict 33]⟩
]
def entries3 : List (Entry 6) := [
⟨49,.derived ⟨524288,0⟩ [.unit 48 3 false,.conflict 19]⟩,
⟨50,.derived ⟨4503599627370496,0⟩ [.unit 48 3 false,.unit 42 4 false,.conflict 23]⟩,
⟨51,.derived ⟨0,0⟩ [.unit 50 52 true,.unit 49 19 true,.unit 43 20 true,.conflict 11]⟩
]
def tree : Tree 6 := (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.bucket entries3)))
theorem checked0 : entries0.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 9) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 9) = true := by decide +kernel
end UniformD9FiveH57Seed40
end Erdos23SwitchSat
