import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0114 : List LeafMove := [
]

private theorem ok0114 : verifySharpSlice 6 7 0x4ad 28 22 7 []
    moves0114 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0114 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x4ad) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x4ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0114

private def moves0115 : List LeafMove := [
]

private theorem ok0115 : verifySharpSlice 6 7 0x40465 28 22 7 []
    moves0115 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0115 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x40465) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x40465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0115

private def moves0116 : List LeafMove := [
  ⟨0x7e381f8e07, 0x21c3c0f18778f038000, 12033, 0x6798c543ba210⟩,
]

private theorem ok0116 : verifySharpSlice 6 7 0x10473 28 21 7 []
    moves0116 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0116 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10473) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0116

private def moves0117 : List LeafMove := [
]

private theorem ok0117 : verifySharpSlice 6 7 0x6a3 28 22 7 []
    moves0117 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0117 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x6a3) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x6a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0117

private def moves0118 : List LeafMove := [
]

private theorem ok0118 : verifySharpSlice 6 7 0x86a3 28 21 7 []
    moves0118 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0118 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x86a3) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x86a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0118

private def moves0119 : List LeafMove := [
]

private theorem ok0119 : verifySharpSlice 6 7 0xb0b 28 22 7 []
    moves0119 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0119 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0xb0b) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0xb0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0119

private def moves0120 : List LeafMove := [
]

private theorem ok0120 : verifySharpSlice 6 7 0x10623 28 22 7 []
    moves0120 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0120 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10623) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0120

private def moves0121 : List LeafMove := [
]

private theorem ok0121 : verifySharpSlice 6 7 0x100073 28 22 7 []
    moves0121 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0121 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x100073) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x100073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0121

private def moves0122 : List LeafMove := [
  ⟨0x7e38e07e07, 0x21c3c60e7878f038000, 10581, 0x6a798c543b210⟩,
]

private theorem ok0122 : verifySharpSlice 6 7 0x1070b 28 21 7 []
    moves0122 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0122 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1070b) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1070b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0122

private def moves0123 : List LeafMove := [
]

private theorem ok0123 : verifySharpSlice 6 7 0x2084d 28 22 7 []
    moves0123 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0123 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2084d) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2084d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0123

private def moves0124 : List LeafMove := [
]

private theorem ok0124 : verifySharpSlice 6 7 0x2a63 28 21 7 []
    moves0124 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0124 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2a63) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2a63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0124

private def moves0125 : List LeafMove := [
]

private theorem ok0125 : verifySharpSlice 6 7 0x406a3 28 21 7 []
    moves0125 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0125 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x406a3) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x406a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0125

private def moves0126 : List LeafMove := [
  ⟨0x7e07e38e07, 0x101c3c2717887f038000, 10208, 0x6897acb543210⟩,
]

private theorem ok0126 : verifySharpSlice 6 7 0x8052d 28 21 7 []
    moves0126 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0126 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8052d) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8052d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0126

private def moves0127 : List LeafMove := [
  ⟨0x7e07e38e07, 0x201c1c2f17887f038000, 10532, 0x86a97c543b210⟩,
  ⟨0x7e07e38666, 0x20980caf17887f038000, 10531, 0x86a97cb435021⟩,
  ⟨0x7e07e382f4, 0x20d005af17887f038000, 10531, 0x86a97bc543210⟩,
  ⟨0x7e07e381f8, 0x20e003af17887f038000, 10532, 0x86a97b543c210⟩,
]

private theorem ok0127 : verifySharpSlice 6 7 0x10016d 28 21 7 []
    moves0127 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0127 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10016d) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10016d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0127

private def moves0128 : List LeafMove := [
  ⟨0x7e07e381f8, 0xe043af17887f038000, 12911, 0x786a9b543c210⟩,
  ⟨0x7e07e381d9, 0x6443af17887f038000, 12819, 0x786a90b43c215⟩,
  ⟨0x7e07e381cb, 0x2c43af17887f038000, 10819, 0x867a9b103c254⟩,
  ⟨0x7e07e381c7, 0x1c43af17887f038000, 10826, 0x867a9b210c543⟩,
]

private theorem ok0128 : verifySharpSlice 6 7 0x96d 28 21 7 []
    moves0128 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0128 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x96d) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x96d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0128

private def moves0129 : List LeafMove := [
  ⟨0x7e07e07e39, 0xe69c40e7887f038000, 7146, 0xa86b97c054321⟩,
  ⟨0x7e07e07e1b, 0x6e9c40e7887f038000, 9638, 0xa8b976c431052⟩,
  ⟨0x7e07e07e0f, 0x3e9c40e7887f038000, 7146, 0xb97a86c321054⟩,
]

private theorem ok0129 : verifySharpSlice 6 7 0x520d 28 22 7 []
    moves0129 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0129 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x520d) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x520d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0129

end IndependentCoreLight
