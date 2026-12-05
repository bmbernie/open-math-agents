import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0669 : List LeafMove := [
  ⟨0x3cc3c3cc1, 0x8446039238c86e70c0, 2742, 0x732458690ab1c⟩,
  ⟨0x3cc3c3c43, 0x8c42039238c86e70c0, 11721, 0x4527310986cab⟩,
  ⟨0x3cc3c34c3, 0x8c46029238c86e70c0, 2786, 0x7524310986cba⟩,
  ⟨0x3cc3c1cc3, 0x8c46039218c86e70c0, 2860, 0x732458609cab1⟩,
  ⟨0x3cc343cc3, 0x8c46039238486e70c0, 5221, 0x274539106cb8a⟩,
  ⟨0x3cc1c3cc3, 0x8c46039238c82e70c0, 6702, 0x432590786c1ba⟩,
  ⟨0x3cc1c3c63, 0x8c43039238c82e70c0, 7980, 0x2451370986cba⟩,
  ⟨0x3c43c3cc3, 0x8c46039238c86a70c0, 5231, 0x274531098c6ab⟩,
  ⟨0x34c3c3cc9, 0xa446039238c86e50c0, 397, 0x3247059681cba⟩,
  ⟨0x34c3c3cc3, 0x8c46039238c86e50c0, 1238, 0x2743105968cab⟩,
  ⟨0x166969a69, 0xa443035298692b5840, 7812, 0x1753240968cab⟩,
  ⟨0x166969669, 0xa44302d298692b5840, 2501, 0x721590468c3ab⟩,
]

private theorem ok0669 : verifySharpSlice 4 9 0x2100ca23 26 17 9 []
    moves0669 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0669 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2100ca23) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2100ca23 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0669

private def moves0679 : List LeafMove := [
]

private theorem ok0679 : verifySharpSlice 4 9 0x89460d 26 17 9 []
    moves0679 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0679 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x89460d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x89460d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0679

private def moves0682 : List LeafMove := [
]

private theorem ok0682 : verifySharpSlice 4 9 0x408000625 26 19 9 []
    moves0682 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0682 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408000625) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408000625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0682

private def moves0683 : List LeafMove := [
]

private theorem ok0683 : verifySharpSlice 4 9 0x80008402d 26 19 9 []
    moves0683 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0683 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80008402d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80008402d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0683

private def moves0685 : List LeafMove := [
  ⟨0x3ccc33cc3, 0x8d06218834338e70c0, 901, 0x3249810576bac⟩,
  ⟨0x3ccc31ce3, 0x8d07218814338e70c0, 4634, 0x324057b186a9c⟩,
  ⟨0x3ccc13ec3, 0x8d0621c834138e70c0, 4634, 0x324056a197b8c⟩,
  ⟨0x34cc33ccb, 0xad06218834338e50c0, 112, 0x23498c1076ba5⟩,
]

private theorem ok0685 : verifySharpSlice 4 9 0x2408210b 26 18 9 []
    moves0685 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0685 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2408210b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2408210b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0685

end IndependentCoreLight
