import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0130 : List LeafMove := [
  ⟨0x7e07e07e38, 0xe23c10f7887f038000, 11998, 0x76b9a8543c210⟩,
  ⟨0x7e07e07e19, 0x663c10f7887f038000, 11965, 0x76b9a8043c215⟩,
  ⟨0x7e07e07e0b, 0x2e3c10f7887f038000, 11965, 0x67a8b9310c542⟩,
  ⟨0x7e07e07e07, 0x1e3c10f7887f038000, 11998, 0x67a8b9210c543⟩,
]

private theorem ok0130 : verifySharpSlice 6 7 0x44ad 28 21 7 []
    moves0130 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0130 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x44ad) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x44ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0130

private def moves0131 : List LeafMove := [
  ⟨0x7e381f81f8, 0x1e283c708778f038000, 4345, 0x6b9a87543c210⟩,
]

private theorem ok0131 : verifySharpSlice 6 7 0xd213 28 21 7 []
    moves0131 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0131 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0xd213) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0xd213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0131

private def moves0132 : List LeafMove := [
]

private theorem ok0132 : verifySharpSlice 6 7 0x10713 28 21 7 []
    moves0132 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0132 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10713) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10713 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0132

private def moves0133 : List LeafMove := [
  ⟨0x7e07e38e07, 0x21c9c0f17887f038000, 12830, 0x7869bac543210⟩,
]

private theorem ok0133 : verifySharpSlice 6 7 0x1106d 28 21 7 []
    moves0133 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0133 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1106d) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0133

private def moves0134 : List LeafMove := [
]

private theorem ok0134 : verifySharpSlice 6 7 0x8402d 28 22 7 []
    moves0134 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0134 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8402d) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8402d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0134

private def moves0135 : List LeafMove := [
  ⟨0x7e381f81f8, 0x20e2038f18778f038000, 7559, 0x6b987ac543210⟩,
]

private theorem ok0135 : verifySharpSlice 6 7 0x104073 28 21 7 []
    moves0135 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0135 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x104073) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x104073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0135

private def moves0136 : List LeafMove := [
  ⟨0x7e071f8e38, 0x1e03c6708787f038000, 11081, 0x6798a543cb210⟩,
]

private theorem ok0136 : verifySharpSlice 6 7 0x8715 28 21 7 []
    moves0136 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0136 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8715) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8715 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0136

private def moves0137 : List LeafMove := [
]

private theorem ok0137 : verifySharpSlice 6 7 0x4108b 28 22 7 []
    moves0137 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0137 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x4108b) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x4108b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0137

private def moves0138 : List LeafMove := [
]

private theorem ok0138 : verifySharpSlice 6 7 0x80625 28 22 7 []
    moves0138 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0138 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x80625) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x80625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0138

private def moves0139 : List LeafMove := [
  ⟨0x7e071f8e38, 0x4e03c4f08787f038000, 11854, 0x6798ac543b210⟩,
]

private theorem ok0139 : verifySharpSlice 6 7 0x20655 28 21 7 []
    moves0139 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0139 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x20655) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x20655 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0139

private def moves0140 : List LeafMove := [
]

private theorem ok0140 : verifySharpSlice 6 7 0x1002a3 28 22 7 []
    moves0140 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0140 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1002a3) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0140

private def moves0141 : List LeafMove := [
]

private theorem ok0141 : verifySharpSlice 6 7 0x1520b 28 21 7 []
    moves0141 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0141 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1520b) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1520b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0141

private def moves0142 : List LeafMove := [
]

private theorem ok0142 : verifySharpSlice 6 7 0x114223 28 21 7 []
    moves0142 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0142 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x114223) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x114223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0142

private def moves0143 : List LeafMove := [
]

private theorem ok0143 : verifySharpSlice 4 9 0x844b 26 20 9 []
    moves0143 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0143 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x844b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0143

private def moves0144 : List LeafMove := [
]

private theorem ok0144 : verifySharpSlice 4 9 0x20844b 26 19 9 []
    moves0144 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0144 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20844b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0144

private def moves0145 : List LeafMove := [
]

private theorem ok0145 : verifySharpSlice 4 9 0x1020844b 26 18 9 []
    moves0145 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0145 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020844b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0145

end IndependentCoreLight
