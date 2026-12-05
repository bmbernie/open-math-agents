import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0369 : List LeafMove := [
  ⟨0x3cc3ccc33, 0x8c119188c1c86e70c0, 2862, 0x74325106cb8a9⟩,
  ⟨0x3cc1cec33, 0x8c119188e1c82e70c0, 13027, 0x5324107698cba⟩,
  ⟨0x3cc1ce633, 0x8c1190c8e1c82e70c0, 5502, 0x1524073698acb⟩,
  ⟨0x3cc1cce33, 0x8c1191c8c1c82e70c0, 13027, 0x53241076a8cb9⟩,
  ⟨0x3cc1c6e33, 0x8c1191c861c82e70c0, 5502, 0x15240736a89cb⟩,
  ⟨0x34c3cccb3, 0x8c159188c1c86e50c0, 609, 0x3274510b68ca9⟩,
  ⟨0x34c3ccc3b, 0xac119188c1c86e50c0, 609, 0x3274510c68ba9⟩,
  ⟨0x1669e6699, 0xa41490c861e92b5840, 4382, 0x752103846cba9⟩,
]

private theorem ok0369 : verifySharpSlice 4 9 0x20442063 26 18 9 []
    moves0369 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0369 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20442063) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20442063 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0369

private def moves0370 : List LeafMove := [
]

private theorem ok0370 : verifySharpSlice 4 9 0x10240a65 26 17 9 []
    moves0370 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0370 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10240a65) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10240a65 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0370

private def moves0371 : List LeafMove := [
  ⟨0x3c3ccc53, 0x4c0a8589c9c8764c00, 1493, 0x2457039861cab⟩,
  ⟨0x3c3ccc35, 0x54098589c9c8764c00, 1493, 0x2457039861bac⟩,
  ⟨0x3c3ccc33, 0x4c098589c9c8764c00, 10975, 0x4571032698acb⟩,
]

private theorem ok0371 : verifySharpSlice 4 9 0x10212665 26 16 9 []
    moves0371 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0371 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10212665) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10212665 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0371

private def moves0372 : List LeafMove := [
]

private theorem ok0372 : verifySharpSlice 4 9 0x20408713 26 17 9 []
    moves0372 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0372 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20408713) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20408713 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0372

private def moves0373 : List LeafMove := [
]

private theorem ok0373 : verifySharpSlice 4 9 0x5156d 26 16 9 []
    moves0373 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0373 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x5156d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x5156d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0373

private def moves0374 : List LeafMove := [
]

private theorem ok0374 : verifySharpSlice 4 9 0x80a96d 26 16 9 []
    moves0374 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0374 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80a96d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80a96d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0374

end IndependentCoreLight
