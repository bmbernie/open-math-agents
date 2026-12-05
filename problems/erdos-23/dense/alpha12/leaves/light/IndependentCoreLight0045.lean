import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0606 : List LeafMove := [
]

private theorem ok0606 : verifySharpSlice 4 9 0x1020d0b3 26 16 9 []
    moves0606 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0606 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020d0b3) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020d0b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0606

private def moves0607 : List LeafMove := [
]

private theorem ok0607 : verifySharpSlice 4 9 0x8c92d 26 17 9 []
    moves0607 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0607 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8c92d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8c92d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0607

private def moves0608 : List LeafMove := [
]

private theorem ok0608 : verifySharpSlice 4 9 0x294533 26 16 9 []
    moves0608 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0608 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x294533) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x294533 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0608

private def moves0612 : List LeafMove := [
]

private theorem ok0612 : verifySharpSlice 4 9 0x311273 26 16 9 []
    moves0612 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0612 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x311273) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x311273 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0612

private def moves0613 : List LeafMove := [
]

private theorem ok0613 : verifySharpSlice 4 9 0x10244933 26 16 9 []
    moves0613 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0613 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10244933) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10244933 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0613

end IndependentCoreLight
