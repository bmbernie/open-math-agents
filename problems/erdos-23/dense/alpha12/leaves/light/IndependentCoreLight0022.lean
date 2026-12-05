import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0316 : List LeafMove := [
  ⟨0x3c3cc33cc, 0x3006106235cb91f0c0, 9696, 0x327564108a9cb⟩,
  ⟨0x3c3cc33c5, 0x1406106235cb91f0c0, 4376, 0x206475318a9cb⟩,
  ⟨0x3c3cc33c3, 0xc06106235cb91f0c0, 4285, 0x107564328a9bc⟩,
  ⟨0x3c3cc335c, 0x3002906235cb91f0c0, 4376, 0x206475318a9bc⟩,
  ⟨0x3c3cc335a, 0x2802906235cb91f0c0, 4320, 0x107564328a9cb⟩,
  ⟨0x3c3cc3359, 0x2402906235cb91f0c0, 7039, 0x75643218a9cb⟩,
  ⟨0x3c3cc3356, 0x1802906235cb91f0c0, 4678, 0x75102648a93cb⟩,
  ⟨0x3c3cc3355, 0x1402906235cb91f0c0, 4346, 0x27564183a9cb⟩,
  ⟨0x3c3cc3353, 0xc02906235cb91f0c0, 4325, 0x17564283a9bc⟩,
  ⟨0x3c3cc333c, 0x3001906235cb91f0c0, 4285, 0x107564328a9cb⟩,
  ⟨0x3c3cc3335, 0x1401906235cb91f0c0, 4325, 0x17564283a9cb⟩,
  ⟨0x3c3cc3333, 0xc01906235cb91f0c0, 4519, 0x1075648a932cb⟩,
]

private theorem ok0316 : verifySharpSlice 4 9 0x4096d 26 18 9 []
    moves0316 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0316 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4096d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4096d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0316

private def moves0320 : List LeafMove := [
]

private theorem ok0320 : verifySharpSlice 4 9 0x209a73 26 16 9 []
    moves0320 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0320 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x209a73) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x209a73 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0320

private def moves0322 : List LeafMove := [
  ⟨0x33cc3cc3, 0x4c0e038836cd89cc00, 9627, 0x4765321089bac⟩,
  ⟨0x33cc3c5a, 0x680a838836cd89cc00, 9626, 0x4765321089acb⟩,
  ⟨0x33cc3c3c, 0x7009838836cd89cc00, 9627, 0x4765321089cab⟩,
  ⟨0x33cc35ca, 0x680e02a836cd89cc00, 9626, 0x4765321089bca⟩,
  ⟨0x33cc35ac, 0x700d02a836cd89cc00, 9626, 0x4765321089cba⟩,
  ⟨0x33cc33cc, 0x700e026836cd89cc00, 9627, 0x4765321089cba⟩,
]

private theorem ok0322 : verifySharpSlice 4 9 0x1020a1b3 26 16 9 []
    moves0322 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0322 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020a1b3) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020a1b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0322

private def moves0325 : List LeafMove := [
]

private theorem ok0325 : verifySharpSlice 4 9 0x12a63 26 18 9 []
    moves0325 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0325 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x12a63) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x12a63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0325

private def moves0327 : List LeafMove := [
]

private theorem ok0327 : verifySharpSlice 4 9 0x20a6a5 26 17 9 []
    moves0327 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0327 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20a6a5) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20a6a5 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0327

private def moves0330 : List LeafMove := [
]

private theorem ok0330 : verifySharpSlice 4 9 0x102089b3 26 16 9 []
    moves0330 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0330 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102089b3) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102089b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0330

private def moves0331 : List LeafMove := [
  ⟨0x3c3cc33de, 0x3806a07030cb91f0c0, 535, 0x103287564cba9⟩,
  ⟨0x3c3c5aad7, 0x1c06a150a05b91f0c0, 1330, 0x312086754cba9⟩,
  ⟨0x3c3c5aa7d, 0x3403a150a05b91f0c0, 1330, 0x312086754bca9⟩,
  ⟨0x3c3c3cc7b, 0x2c03a190c03b91f0c0, 535, 0x321086475cba9⟩,
]

private theorem ok0331 : verifySharpSlice 4 9 0x8402d 26 20 9 []
    moves0331 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0331 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8402d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8402d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0331

end IndependentCoreLight
