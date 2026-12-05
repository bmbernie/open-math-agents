import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0001 : List LeafMove := [
  ⟨0x7e38e386c7, 0x1c0d8f07878f038000, 3265, 0x643b5a987c102⟩,
  ⟨0x7e38e383d3, 0x4c078f07878f038000, 3263, 0x6345ba987c102⟩,
  ⟨0x7e38e383cb, 0x2c078f07878f038000, 3264, 0x6354ba987c102⟩,
  ⟨0x7e38e383c7, 0x1c078f07878f038000, 3262, 0x6354ba987c210⟩,
  ⟨0x7e38e382d7, 0x5c058f07878f038000, 3263, 0x6435ca987b102⟩,
  ⟨0x7e38e382cf, 0x3c058f07878f038000, 3264, 0x6354ca987b102⟩,
  ⟨0x7e38e381db, 0x6c038f07878f038000, 3265, 0x643c5a987b102⟩,
  ⟨0x7e38e381cf, 0x3c038f07878f038000, 3262, 0x6354ca987b210⟩,
]

private theorem ok0001 : verifySharpSlice 6 7 0x4b 26 22 7 []
    moves0001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0001 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x4b) 26 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x4b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0001

private def moves0002 : List LeafMove := [
  ⟨0x7e38e38e07, 0x1c3c0f07878f038000, 5023, 0x6543ba987c210⟩,
]

private theorem ok0002 : verifySharpSlice 6 7 0x44b 26 21 7 []
    moves0002 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0002 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x44b) 26 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x44b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0002

private def moves0027 : List LeafMove := [
]

private theorem ok0027 : verifySharpSlice 6 7 0x100203 26 22 7 []
    moves0027 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0027 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x100203) 26 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x100203 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0027

private def moves0032 : List LeafMove := [
]

private theorem ok0032 : verifySharpSlice 6 7 0x2a3 26 21 7 []
    moves0032 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0032 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2a3) 26 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0032

private def moves0033 : List LeafMove := [
]

private theorem ok0033 : verifySharpSlice 6 7 0x6a3 26 20 7 []
    moves0033 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0033 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x6a3) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x6a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0033

end IndependentCoreLight
