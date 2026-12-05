import WeightedSwitchPackedTree

namespace Erdos23SwitchSat
open Packed
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace UniformD9FiveH60Seed00
def weights : List ℕ := [2,2,2,2,2,2]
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
⟨11,.initial (.triangle 1 2 3)⟩,
⟨12,.initial (.triangle 1 2 4)⟩,
⟨13,.initial (.triangle 1 2 5)⟩,
⟨14,.initial (.triangle 1 3 4)⟩,
⟨15,.initial (.triangle 1 3 5)⟩,
⟨16,.initial (.triangle 1 4 5)⟩
]
def entries1 : List (Entry 6) := [
⟨17,.initial (.triangle 2 3 4)⟩,
⟨18,.initial (.triangle 2 3 5)⟩,
⟨19,.initial (.triangle 2 4 5)⟩,
⟨20,.initial (.triangle 3 4 5)⟩,
⟨21,.initial (.switch [0,1,2] [(0,1),(0,2),(1,2)])⟩,
⟨22,.initial (.switch [0,1,3] [(0,1),(0,3),(1,3)])⟩,
⟨23,.initial (.switch [0,1,4] [(0,1),(0,4),(1,4)])⟩,
⟨24,.initial (.switch [0,1,5] [(0,1),(0,5),(1,5)])⟩,
⟨25,.initial (.switch [0,2,3] [(0,2),(0,3),(2,3)])⟩,
⟨26,.initial (.switch [0,2,4] [(0,2),(0,4),(2,4)])⟩,
⟨27,.initial (.switch [0,2,5] [(0,2),(0,5),(2,5)])⟩,
⟨28,.initial (.switch [0,3,4] [(0,3),(0,4),(3,4)])⟩,
⟨29,.initial (.switch [0,3,5] [(0,3),(0,5),(3,5)])⟩,
⟨30,.initial (.switch [0,4,5] [(0,4),(0,5),(4,5)])⟩,
⟨31,.initial (.switch [1,2,3] [(1,2),(1,3),(2,3)])⟩,
⟨32,.initial (.switch [1,2,4] [(1,2),(1,4),(2,4)])⟩
]
def entries2 : List (Entry 6) := [
⟨33,.initial (.switch [1,2,5] [(1,2),(1,5),(2,5)])⟩,
⟨34,.initial (.switch [1,3,4] [(1,3),(1,4),(3,4)])⟩,
⟨35,.initial (.switch [1,3,5] [(1,3),(1,5),(3,5)])⟩,
⟨36,.initial (.switch [1,4,5] [(1,4),(1,5),(4,5)])⟩,
⟨37,.initial (.switch [2,3,4] [(2,3),(2,4),(3,4)])⟩,
⟨38,.initial (.switch [2,3,5] [(2,3),(2,5),(3,5)])⟩,
⟨39,.initial (.switch [2,4,5] [(2,4),(2,5),(4,5)])⟩,
⟨40,.initial (.switch [3,4,5] [(3,4),(3,5),(4,5)])⟩,
⟨41,.derived ⟨590304817695399346176,0⟩ [.unit 40 52 true,.unit 38 35 true,.unit 39 36 true,.conflict 17]⟩,
⟨42,.derived ⟨590304817557962489856,0⟩ [.unit 40 52 true,.unit 35 19 true,.unit 36 20 true,.conflict 14]⟩,
⟨43,.derived ⟨590304817557960392736,0⟩ [.unit 40 52 true,.unit 29 3 true,.unit 30 4 true,.conflict 8]⟩,
⟨44,.derived ⟨590304817557960392704,0⟩ [.unit 41 37 true,.unit 42 21 true,.unit 13 18 false,.unit 43 5 true,.unit 4 1 false,.unit 7 2 false,.conflict 21]⟩,
⟨45,.derived ⟨0,9007199256838176⟩ [.unit 9 3 false,.unit 15 19 false,.unit 4 1 false,.conflict 22]⟩,
⟨46,.derived ⟨0,9007336693694496⟩ [.unit 9 3 false,.unit 18 35 false,.unit 7 2 false,.conflict 25]⟩,
⟨47,.derived ⟨590295810358705651712,32⟩ [.unit 44 53 true,.unit 45 21 false,.unit 36 20 true,.unit 46 37 false,.unit 39 36 true,.unit 33 18 true,.conflict 12]⟩,
⟨48,.derived ⟨590295810496144605184,0⟩ [.unit 47 5 false,.unit 30 4 true,.unit 39 36 true,.unit 27 2 true,.conflict 6]⟩
]
def entries3 : List (Entry 6) := [
⟨49,.derived ⟨590295810358707748864,0⟩ [.unit 47 5 false,.unit 30 4 true,.unit 36 20 true,.unit 24 1 true,.conflict 3]⟩,
⟨50,.derived ⟨590295810358705651712,0⟩ [.unit 44 53 true,.unit 48 37 true,.unit 18 35 false,.unit 49 21 true,.unit 15 19 false,.unit 13 18 false,.conflict 31]⟩,
⟨51,.derived ⟨0,137441050624⟩ [.unit 50 69 true,.unit 16 20 false,.unit 19 36 false,.unit 13 18 false,.conflict 32]⟩,
⟨52,.derived ⟨0,9007199256838144⟩ [.unit 50 69 true,.unit 16 20 false,.unit 20 52 false,.unit 15 19 false,.conflict 34]⟩,
⟨53,.derived ⟨32,2097152⟩ [.unit 51 37 false,.unit 27 2 true,.unit 52 53 false,.unit 29 3 true,.unit 38 35 true,.conflict 5]⟩,
⟨54,.derived ⟨9007199254741024,0⟩ [.unit 53 21 false,.unit 24 1 true,.unit 29 3 true,.unit 35 19 true,.conflict 2]⟩,
⟨55,.derived ⟨137438953504,0⟩ [.unit 53 21 false,.unit 24 1 true,.unit 27 2 true,.unit 33 18 true,.conflict 1]⟩,
⟨56,.derived ⟨32,0⟩ [.unit 50 69 true,.unit 54 53 true,.unit 20 52 false,.unit 55 37 true,.unit 19 36 false,.unit 18 35 false,.conflict 37]⟩,
⟨57,.derived ⟨0,16⟩ [.unit 56 5 true,.unit 50 69 true,.conflict 10]⟩,
⟨58,.derived ⟨0,137438953472⟩ [.unit 50 69 true,.unit 56 5 true,.unit 57 4 false,.unit 19 36 false,.unit 7 2 false,.conflict 26]⟩,
⟨59,.derived ⟨9007199256838144,0⟩ [.unit 58 37 false,.unit 33 18 true,.unit 35 19 true,.unit 38 35 true,.conflict 11]⟩,
⟨60,.derived ⟨0,9007199254740992⟩ [.unit 50 69 true,.unit 56 5 true,.unit 57 4 false,.unit 20 52 false,.unit 9 3 false,.conflict 28]⟩,
⟨61,.derived ⟨2097152,0⟩ [.unit 60 53 false,.conflict 59]⟩,
⟨62,.derived ⟨0,1048576⟩ [.unit 61 21 true,.unit 50 69 true,.conflict 16]⟩,
⟨63,.derived ⟨0,2⟩ [.unit 61 21 true,.unit 56 5 true,.conflict 4]⟩,
⟨64,.derived ⟨0,0⟩ [.unit 63 1 false,.unit 62 20 false,.unit 57 4 false,.conflict 23]⟩
]
def tree : Tree 6 := (.split 33 (.split 17 (.bucket entries0) (.bucket entries1)) (.split 49 (.bucket entries2) (.bucket entries3)))
theorem checked0 : entries0.all (tree.checkEntry gain 6) = true := by decide +kernel
theorem checked1 : entries1.all (tree.checkEntry gain 6) = true := by decide +kernel
theorem checked2 : entries2.all (tree.checkEntry gain 6) = true := by decide +kernel
theorem checked3 : entries3.all (tree.checkEntry gain 6) = true := by decide +kernel
end UniformD9FiveH60Seed00
end Erdos23SwitchSat
