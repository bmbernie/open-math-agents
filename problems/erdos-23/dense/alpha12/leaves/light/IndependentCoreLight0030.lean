import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0418 : List LeafMove := [
]

private theorem ok0418 : verifySharpSlice 4 9 0xda73 26 16 9 []
    moves0418 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0418 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xda73) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xda73 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0418

private def moves0419 : List LeafMove := [
]

private theorem ok0419 : verifySharpSlice 4 9 0x20e1b3 26 16 9 []
    moves0419 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0419 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20e1b3) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20e1b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0419

private def moves0421 : List LeafMove := [
]

private theorem ok0421 : verifySharpSlice 4 9 0x41156d 26 16 9 []
    moves0421 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0421 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x41156d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x41156d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0421

private def moves0422 : List LeafMove := [
]

private theorem ok0422 : verifySharpSlice 4 9 0x8a5b3 26 16 9 []
    moves0422 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0422 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8a5b3) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8a5b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0422

private def moves0423 : List LeafMove := [
]

private theorem ok0423 : verifySharpSlice 4 9 0x2825b3 26 16 9 []
    moves0423 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0423 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2825b3) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2825b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0423

private def moves0428 : List LeafMove := [
]

private theorem ok0428 : verifySharpSlice 4 9 0x2042056d 26 16 9 []
    moves0428 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0428 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2042056d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2042056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0428

end IndependentCoreLight
