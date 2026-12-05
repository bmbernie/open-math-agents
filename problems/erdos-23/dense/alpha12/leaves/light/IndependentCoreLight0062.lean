import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0953 : List LeafMove := [
  ⟨0x3c3cccc33, 0xc018385c5cb91f0c0, 5137, 0x4632109875acb⟩,
]

private theorem ok0953 : verifySharpSlice 4 9 0x956d 27 18 9 []
    moves0953 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0953 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x956d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0953

private def moves0954 : List LeafMove := [
]

private theorem ok0954 : verifySharpSlice 4 9 0x82046d 27 19 9 []
    moves0954 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0954 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x82046d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x82046d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0954

private def moves0955 : List LeafMove := [
]

private theorem ok0955 : verifySharpSlice 4 9 0x20916d 27 18 9 []
    moves0955 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0955 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20916d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0955

private def moves0956 : List LeafMove := [
]

private theorem ok0956 : verifySharpSlice 4 9 0x20956d 27 17 9 []
    moves0956 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0956 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20956d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0956

private def moves0957 : List LeafMove := [
]

private theorem ok0957 : verifySharpSlice 4 9 0x4082044d 27 19 9 []
    moves0957 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0957 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4082044d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4082044d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0957

private def moves0958 : List LeafMove := [
]

private theorem ok0958 : verifySharpSlice 4 9 0x1020912d 27 18 9 []
    moves0958 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0958 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020912d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020912d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0958

private def moves0959 : List LeafMove := [
]

private theorem ok0959 : verifySharpSlice 4 9 0x1020916d 27 17 9 []
    moves0959 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0959 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020916d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0959

private def moves0960 : List LeafMove := [
]

private theorem ok0960 : verifySharpSlice 4 9 0x1020956d 27 16 9 []
    moves0960 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0960 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020956d) 27 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0960

private def moves0961 : List LeafMove := [
]

private theorem ok0961 : verifySharpSlice 4 9 0x2956d 27 17 9 []
    moves0961 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0961 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2956d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0961

private def moves0962 : List LeafMove := [
]

private theorem ok0962 : verifySharpSlice 4 9 0x80956d 27 17 9 []
    moves0962 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0962 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80956d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0962

private def moves0963 : List LeafMove := [
]

private theorem ok0963 : verifySharpSlice 4 9 0x22956d 27 16 9 []
    moves0963 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0963 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x22956d) 27 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x22956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0963

private def moves0964 : List LeafMove := [
]

private theorem ok0964 : verifySharpSlice 4 9 0x4080856d 27 17 9 []
    moves0964 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0964 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4080856d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4080856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0964

private def moves0965 : List LeafMove := [
]

private theorem ok0965 : verifySharpSlice 4 9 0x1022156d 27 16 9 []
    moves0965 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0965 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1022156d) 27 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1022156d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0965

private def moves0966 : List LeafMove := [
]

private theorem ok0966 : verifySharpSlice 4 9 0x4040844b 27 19 9 []
    moves0966 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0966 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4040844b) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4040844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0966

private def moves0967 : List LeafMove := [
]

private theorem ok0967 : verifySharpSlice 4 9 0x408473 27 19 9 []
    moves0967 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0967 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408473) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0967

private def moves0968 : List LeafMove := [
]

private theorem ok0968 : verifySharpSlice 4 9 0x20208465 27 19 9 []
    moves0968 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0968 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208465) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0968

end IndependentCoreLight
