import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0985 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x40c0e0381c4cb91f0c0, 2832, 0x4326875cba910⟩,
]

private theorem ok0985 : verifySharpSlice 4 9 0x10020852d 27 18 9 []
    moves0985 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0985 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10020852d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10020852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0985

private def moves0986 : List LeafMove := [
]

private theorem ok0986 : verifySharpSlice 4 9 0x2020856d 27 17 9 []
    moves0986 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0986 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020856d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0986

private def moves0987 : List LeafMove := [
]

private theorem ok0987 : verifySharpSlice 4 9 0xc52d 27 19 9 []
    moves0987 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0987 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xc52d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xc52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0987

private def moves0988 : List LeafMove := [
]

private theorem ok0988 : verifySharpSlice 4 9 0x209265 27 19 9 []
    moves0988 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0988 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x209265) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x209265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0988

private def moves0989 : List LeafMove := [
]

private theorem ok0989 : verifySharpSlice 4 9 0x20c52d 27 18 9 []
    moves0989 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0989 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20c52d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0989

private def moves0990 : List LeafMove := [
]

private theorem ok0990 : verifySharpSlice 4 9 0x1020a225 27 19 9 []
    moves0990 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0990 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020a225) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020a225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0990

private def moves0991 : List LeafMove := [
]

private theorem ok0991 : verifySharpSlice 4 9 0x10209265 27 18 9 []
    moves0991 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0991 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10209265) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10209265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0991

private def moves0992 : List LeafMove := [
]

private theorem ok0992 : verifySharpSlice 4 9 0x1020c52d 27 17 9 []
    moves0992 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0992 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020c52d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0992

private def moves0993 : List LeafMove := [
]

private theorem ok0993 : verifySharpSlice 4 9 0x410473 27 19 9 []
    moves0993 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0993 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x410473) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x410473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0993

private def moves0994 : List LeafMove := [
  ⟨0x3c3c33ccc, 0x700e0382323b91f0c0, 11783, 0x4532671098cba⟩,
]

private theorem ok0994 : verifySharpSlice 4 9 0x102088ad 27 18 9 []
    moves0994 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0994 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102088ad) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102088ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0994

private def moves0995 : List LeafMove := [
  ⟨0x3cc3cc3d3, 0xc068469c9c86e70c0, 5047, 0x4327059861bac⟩,
  ⟨0x3cc3cc379, 0x24038469c9c86e70c0, 5035, 0x4273015986abc⟩,
  ⟨0x3cc3cc373, 0xc038469c9c86e70c0, 7494, 0x4721035986bac⟩,
  ⟨0x3cc3cc35b, 0x2c028469c9c86e70c0, 5035, 0x4372015986acb⟩,
  ⟨0x3cc3cc33d, 0x34018469c9c86e70c0, 5047, 0x4327059861cab⟩,
  ⟨0x3cc3cc337, 0x1c018469c9c86e70c0, 7494, 0x4721035986cab⟩,
]

private theorem ok0995 : verifySharpSlice 4 9 0x12663 27 19 9 []
    moves0995 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0995 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x12663) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x12663 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0995

private def moves0996 : List LeafMove := [
  ⟨0x3cc3ccc37, 0x1c118388c9c86e70c0, 1664, 0x243710586bca9⟩,
]

private theorem ok0996 : verifySharpSlice 4 9 0x40a263 27 19 9 []
    moves0996 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0996 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40a263) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40a263 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0996

private def moves0997 : List LeafMove := [
  ⟨0x3c3cccc37, 0x1e018181c5cb91f0c0, 1663, 0x243610875bac9⟩,
  ⟨0x3c3ccc5ab, 0x2e0500a1c5cb91f0c0, 1665, 0x342610875ab9c⟩,
  ⟨0x3c3ccc5a7, 0x1e0500a1c5cb91f0c0, 1665, 0x243601875ba9c⟩,
  ⟨0x3c3ccc3c7, 0x1e060061c5cb91f0c0, 1663, 0x243610875abc9⟩,
]

private theorem ok0997 : verifySharpSlice 4 9 0x800056d 27 19 9 []
    moves0997 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0997 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800056d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0997

private def moves0998 : List LeafMove := [
  ⟨0x3cc3ccc3c, 0x30118389c9c86e70c0, 4879, 0x43279865ba10c⟩,
  ⟨0x3cc3ccc35, 0x14118389c9c86e70c0, 5021, 0x427398650ba1c⟩,
  ⟨0x3cc3ccc33, 0xc118389c9c86e70c0, 5130, 0x4732986510bac⟩,
]

private theorem ok0998 : verifySharpSlice 4 9 0x40a663 27 18 9 []
    moves0998 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0998 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40a663) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40a663 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0998

private def moves0999 : List LeafMove := [
]

private theorem ok0999 : verifySharpSlice 4 9 0x2020a223 27 19 9 []
    moves0999 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0999 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020a223) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020a223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0999

private def moves1000 : List LeafMove := [
]

private theorem ok1000 : verifySharpSlice 4 9 0x80000852d 27 19 9 []
    moves1000 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1000 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80000852d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80000852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1000

end IndependentCoreLight
