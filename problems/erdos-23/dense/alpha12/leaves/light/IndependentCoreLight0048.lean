import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0649 : List LeafMove := [
  ⟨0x3c3c3cccc, 0x30860981c23b91f0c0, 4331, 0x326457810ba9c⟩,
  ⟨0x3c3c3ccc5, 0x14860981c23b91f0c0, 3800, 0x236450871a9bc⟩,
  ⟨0x3c3c3ccc3, 0xc860981c23b91f0c0, 3952, 0x326458710a9bc⟩,
  ⟨0x3c1c3c6cb, 0x2c8608c1c23b90f0c0, 5548, 0x234518607abc9⟩,
  ⟨0x343c9cc6b, 0x2c830981c29b91d0c0, 1300, 0x326410857a9bc⟩,
  ⟨0x343c3cccb, 0x2c860981c23b91d0c0, 20, 0x326410857a9cb⟩,
  ⟨0x16969a66d, 0x348308c1a29ad4d840, 5548, 0x1265384079bca⟩,
]

private theorem ok0649 : verifySharpSlice 4 9 0x20204ad 26 18 9 []
    moves0649 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0649 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20204ad) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20204ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0649

private def moves0658 : List LeafMove := [
]

private theorem ok0658 : verifySharpSlice 4 9 0x8884a0b 26 17 9 []
    moves0658 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0658 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8884a0b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8884a0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0658

private def moves0660 : List LeafMove := [
]

private theorem ok0660 : verifySharpSlice 4 9 0x100324213 26 17 9 []
    moves0660 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0660 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100324213) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100324213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0660

private def moves0664 : List LeafMove := [
]

private theorem ok0664 : verifySharpSlice 4 9 0x284933 26 17 9 []
    moves0664 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0664 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x284933) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x284933 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0664

private def moves0665 : List LeafMove := [
]

private theorem ok0665 : verifySharpSlice 4 9 0x108122a3 26 17 9 []
    moves0665 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0665 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x108122a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x108122a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0665

private def moves0666 : List LeafMove := [
]

private theorem ok0666 : verifySharpSlice 4 9 0x20040a2a3 26 17 9 []
    moves0666 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0666 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20040a2a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20040a2a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0666

private def moves0668 : List LeafMove := [
]

private theorem ok0668 : verifySharpSlice 4 9 0x3122a3 26 17 9 []
    moves0668 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0668 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x3122a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x3122a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0668

end IndependentCoreLight
