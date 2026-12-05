import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0969 : List LeafMove := [
]

private theorem ok0969 : verifySharpSlice 4 9 0x80208465 27 19 9 []
    moves0969 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0969 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80208465) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80208465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0969

private def moves0970 : List LeafMove := [
]

private theorem ok0970 : verifySharpSlice 4 9 0x20208473 27 18 9 []
    moves0970 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0970 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208473) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0970

private def moves0971 : List LeafMove := [
]

private theorem ok0971 : verifySharpSlice 4 9 0x2086a3 27 19 9 []
    moves0971 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0971 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2086a3) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2086a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0971

private def moves0972 : List LeafMove := [
]

private theorem ok0972 : verifySharpSlice 4 9 0x102086a3 27 18 9 []
    moves0972 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0972 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102086a3) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102086a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0972

private def moves0973 : List LeafMove := [
]

private theorem ok0973 : verifySharpSlice 4 9 0x40870b 27 19 9 []
    moves0973 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0973 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40870b) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40870b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0973

private def moves0974 : List LeafMove := [
]

private theorem ok0974 : verifySharpSlice 4 9 0x20208623 27 19 9 []
    moves0974 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0974 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208623) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0974

private def moves0975 : List LeafMove := [
]

private theorem ok0975 : verifySharpSlice 4 9 0x800008473 27 19 9 []
    moves0975 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0975 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800008473) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800008473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0975

private def moves0976 : List LeafMove := [
]

private theorem ok0976 : verifySharpSlice 4 9 0x2020870b 27 18 9 []
    moves0976 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0976 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020870b) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020870b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0976

private def moves0977 : List LeafMove := [
]

private theorem ok0977 : verifySharpSlice 4 9 0x40208493 27 19 9 []
    moves0977 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0977 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40208493) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40208493 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0977

private def moves0978 : List LeafMove := [
]

private theorem ok0978 : verifySharpSlice 4 9 0x1056d 27 19 9 []
    moves0978 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0978 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1056d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0978

private def moves0979 : List LeafMove := [
]

private theorem ok0979 : verifySharpSlice 4 9 0x40852d 27 19 9 []
    moves0979 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0979 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40852d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0979

private def moves0980 : List LeafMove := [
  ⟨0x3c3cccc37, 0x1c818381c4cb91f0c0, 1654, 0x243610875bca9⟩,
]

private theorem ok0980 : verifySharpSlice 4 9 0x200852d 27 19 9 []
    moves0980 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0980 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x200852d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x200852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0980

private def moves0981 : List LeafMove := [
  ⟨0x3c3cccc35, 0x14118381c5cb91f0c0, 4875, 0x42365870ba91c⟩,
  ⟨0x3c3cccc33, 0xc118381c5cb91f0c0, 5016, 0x432658710ba9c⟩,
]

private theorem ok0981 : verifySharpSlice 4 9 0x40856d 27 18 9 []
    moves0981 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0981 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40856d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0981

private def moves0982 : List LeafMove := [
]

private theorem ok0982 : verifySharpSlice 4 9 0x20208525 27 19 9 []
    moves0982 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0982 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208525) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0982

private def moves0983 : List LeafMove := [
]

private theorem ok0983 : verifySharpSlice 4 9 0x80208525 27 19 9 []
    moves0983 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0983 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80208525) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80208525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0983

private def moves0984 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x8c0e0381c4cb91f0c0, 4458, 0x432657c8ba910⟩,
]

private theorem ok0984 : verifySharpSlice 4 9 0x2020852d 27 18 9 []
    moves0984 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0984 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020852d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0984

end IndependentCoreLight
