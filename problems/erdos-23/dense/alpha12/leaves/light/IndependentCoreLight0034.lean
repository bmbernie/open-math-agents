import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0466 : List LeafMove := [
]

private theorem ok0466 : verifySharpSlice 4 9 0x2020d20b 26 17 9 []
    moves0466 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0466 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020d20b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020d20b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0466

private def moves0467 : List LeafMove := [
  ⟨0x3c3c33ccc, 0x30260388323b91f0c0, 10289, 0x6475321098bac⟩,
  ⟨0x3c3c33cc5, 0x14260388323b91f0c0, 12968, 0x76452031ba98c⟩,
  ⟨0x3c3c33cc3, 0xc260388323b91f0c0, 10289, 0x75641032ba98c⟩,
]

private theorem ok0467 : verifySharpSlice 4 9 0x80a0ad 26 18 9 []
    moves0467 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0467 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80a0ad) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80a0ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0467

private def moves0471 : List LeafMove := [
  ⟨0x33c3c3cc, 0x130160261c93d89cc00, 12300, 0x465732108cb9a⟩,
  ⟨0x33c35acc, 0x130160341593d89cc00, 12299, 0x465732108cba9⟩,
  ⟨0x33c33ccc, 0x130160381393d89cc00, 12300, 0x465732108cba9⟩,
]

private theorem ok0471 : verifySharpSlice 4 9 0x40408673 26 16 9 []
    moves0471 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0471 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40408673) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40408673 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0471

private def moves0472 : List LeafMove := [
]

private theorem ok0472 : verifySharpSlice 4 9 0x40c52d 26 17 9 []
    moves0472 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0472 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40c52d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0472

private def moves0473 : List LeafMove := [
]

private theorem ok0473 : verifySharpSlice 4 9 0x20209265 26 17 9 []
    moves0473 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0473 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20209265) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20209265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0473

private def moves0474 : List LeafMove := [
]

private theorem ok0474 : verifySharpSlice 4 9 0x200209265 26 17 9 []
    moves0474 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0474 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x200209265) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x200209265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0474

private def moves0475 : List LeafMove := [
  ⟨0x3c33cc5c, 0xb00a8391c43a764c00, 5441, 0x2456308791cab⟩,
  ⟨0x3c33cc3c, 0xb0098391c43a764c00, 10979, 0x4563210879cba⟩,
  ⟨0x3c33c5cc, 0xb00e02b1c43a764c00, 5441, 0x2456308791cba⟩,
  ⟨0x3c33c5ac, 0xb00d02b1c43a764c00, 10980, 0x4563210879cba⟩,
  ⟨0x3c33c59c, 0xb00c82b1c43a764c00, 12998, 0x504632789bac1⟩,
  ⟨0x3c33c56c, 0xb00b02b1c43a764c00, 6244, 0x2456109873cba⟩,
  ⟨0x3c33c53c, 0xb00982b1c43a764c00, 8147, 0x456219783cba⟩,
  ⟨0x3c33c3cc, 0xb00e0271c43a764c00, 10979, 0x4563210879cab⟩,
  ⟨0x3c33c35c, 0xb00a8271c43a764c00, 8147, 0x456219783cab⟩,
]

private theorem ok0475 : verifySharpSlice 4 9 0x2020c52d 26 16 9 []
    moves0475 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0475 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020c52d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0475

end IndependentCoreLight
