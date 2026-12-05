import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0501 : List LeafMove := [
  ⟨0x3cc3ccc33, 0x40c119181c8c86e70c0, 1434, 0x327410856cb9a⟩,
  ⟨0x3cc34cc3b, 0x42c119181c8486e70c0, 410, 0x2734c1056b9a8⟩,
  ⟨0x3cc1cce33, 0x40c1191c1c8c82e70c0, 2753, 0x324105876acb9⟩,
  ⟨0x3cc16ce39, 0x4241191c1c8682e70c0, 1220, 0x324018576abc9⟩,
  ⟨0x34c3cccb3, 0x40c159181c8c86e50c0, 410, 0x2437b1086ca95⟩,
  ⟨0x16a5aea95, 0x414149141e8a8ad5840, 1220, 0x3170258469cba⟩,
  ⟨0x16696e699, 0x4241490c1e8692b5840, 2753, 0x2173085469bca⟩,
]

private theorem ok0501 : verifySharpSlice 4 9 0x100440623 26 18 9 []
    moves0501 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0501 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100440623) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100440623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0501

private def moves0506 : List LeafMove := [
]

private theorem ok0506 : verifySharpSlice 4 9 0x400a2a3 26 18 9 []
    moves0506 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0506 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x400a2a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x400a2a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0506

private def moves0507 : List LeafMove := [
]

private theorem ok0507 : verifySharpSlice 4 9 0x8002a63 26 18 9 []
    moves0507 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0507 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8002a63) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8002a63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0507

private def moves0508 : List LeafMove := [
]

private theorem ok0508 : verifySharpSlice 4 9 0x50a263 26 17 9 []
    moves0508 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0508 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x50a263) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x50a263 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0508

private def moves0509 : List LeafMove := [
  ⟨0x3c3c3cc3c, 0x430418381c83991f0c0, 5255, 0x324781065bca9⟩,
  ⟨0x3c3c1cc3e, 0x438418381c81991f0c0, 12297, 0x73240c156a9b8⟩,
  ⟨0x3c349ccb6, 0x418458381c89891f0c0, 163, 0x243816b057a9c⟩,
  ⟨0x3c343ccbc, 0x430458381c83891f0c0, 2600, 0x324865b710a9c⟩,
  ⟨0x16969ea96, 0x418448341e898d4d840, 1320, 0x3172408569acb⟩,
  ⟨0x16969e696, 0x4184482c1e898d4d840, 8124, 0x2173408569acb⟩,
  ⟨0x16969ae96, 0x4184483c1a898d4d840, 1320, 0x317240856a9cb⟩,
  ⟨0x169696e96, 0x4184483c16898d4d840, 8124, 0x217340856a9cb⟩,
]

private theorem ok0509 : verifySharpSlice 4 9 0x101008625 26 18 9 []
    moves0509 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0509 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x101008625) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x101008625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0509

private def moves0510 : List LeafMove := [
]

private theorem ok0510 : verifySharpSlice 4 9 0x8000406a3 26 18 9 []
    moves0510 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0510 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8000406a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8000406a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0510

end IndependentCoreLight
