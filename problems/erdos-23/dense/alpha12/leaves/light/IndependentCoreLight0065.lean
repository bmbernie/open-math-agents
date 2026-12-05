import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves1001 : List LeafMove := [
  ⟨0x3cc3cccc3, 0x8c0e0388c9c86e70c0, 4668, 0x43275869c10ba⟩,
]

private theorem ok1001 : verifySharpSlice 4 9 0x2020a263 27 18 9 []
    moves1001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1001 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020a263) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020a263 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1001

private def moves1002 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x200c060381c5cb91f0c0, 4665, 0x4326875cb10a9⟩,
  ⟨0x3c3cccc5a, 0x2028028381c5cb91f0c0, 4667, 0x4326875cb10a9⟩,
  ⟨0x3c3cccc3c, 0x2030018381c5cb91f0c0, 4665, 0x4326875bc10a9⟩,
]

private theorem ok1002 : verifySharpSlice 4 9 0x80000856d 27 18 9 []
    moves1002 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1002 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80000856d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80000856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1002

private def moves1003 : List LeafMove := [
]

private theorem ok1003 : verifySharpSlice 4 9 0x2020a663 27 17 9 []
    moves1003 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1003 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020a663) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020a663 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1003

private def moves1004 : List LeafMove := [
]

private theorem ok1004 : verifySharpSlice 4 9 0x4041044d 27 19 9 []
    moves1004 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1004 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4041044d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4041044d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1004

private def moves1005 : List LeafMove := [
  ⟨0x3c3ccc3c5, 0x14060465c5cb91f0c0, 4115, 0x2643509871abc⟩,
  ⟨0x3c3ccc3c3, 0xc060465c5cb91f0c0, 5112, 0x6432598710acb⟩,
  ⟨0x3c3ccc35c, 0x30028465c5cb91f0c0, 4115, 0x2643509871acb⟩,
  ⟨0x3c3ccc35a, 0x28028465c5cb91f0c0, 5113, 0x6432598710acb⟩,
  ⟨0x3c3ccc359, 0x24028465c5cb91f0c0, 9199, 0x6403259871acb⟩,
  ⟨0x3c3ccc356, 0x18028465c5cb91f0c0, 7696, 0x6425109873acb⟩,
  ⟨0x3c3ccc355, 0x14028465c5cb91f0c0, 4116, 0x2640539871acb⟩,
  ⟨0x3c3ccc353, 0xc028465c5cb91f0c0, 7509, 0x6420539871acb⟩,
  ⟨0x3c3ccc33c, 0x30018465c5cb91f0c0, 5112, 0x6432598710abc⟩,
  ⟨0x3c3ccc335, 0x14018465c5cb91f0c0, 7509, 0x6420539871abc⟩,
  ⟨0x3c3ccc333, 0xc018465c5cb91f0c0, 10752, 0x6451032987acb⟩,
]

private theorem ok1005 : verifySharpSlice 4 9 0x1156d 27 18 9 []
    moves1005 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1005 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1156d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1156d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1005

private def moves1006 : List LeafMove := [
  ⟨0x3c3cccc3c, 0x30118981c5cb91f0c0, 4942, 0x3264587a910bc⟩,
  ⟨0x3c3cccc35, 0x14118981c5cb91f0c0, 4992, 0x64235870a91bc⟩,
  ⟨0x3c3cccc33, 0xc118981c5cb91f0c0, 5095, 0x643258710a9bc⟩,
]

private theorem ok1006 : verifySharpSlice 4 9 0x42056d 27 18 9 []
    moves1006 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1006 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x42056d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x42056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1006

private def moves1007 : List LeafMove := [
]

private theorem ok1007 : verifySharpSlice 4 9 0x40956d 27 17 9 []
    moves1007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1007 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40956d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1007

private def moves1008 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x8c260981c1cb91f0c0, 4535, 0x6432579ba810c⟩,
]

private theorem ok1008 : verifySharpSlice 4 9 0x2082046d 27 18 9 []
    moves1008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1008 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2082046d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2082046d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1008

private def moves1009 : List LeafMove := [
]

private theorem ok1009 : verifySharpSlice 4 9 0x2020916d 27 17 9 []
    moves1009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1009 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020916d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1009

private def moves1010 : List LeafMove := [
  ⟨0x169666ac9, 0x8240e0344656ad4d840, 1666, 0x462139875c0ba⟩,
]

private theorem ok1010 : verifySharpSlice 4 9 0x20020916d 27 17 9 []
    moves1010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1010 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20020916d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20020916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1010

private def moves1011 : List LeafMove := [
]

private theorem ok1011 : verifySharpSlice 4 9 0x2020956d 27 16 9 []
    moves1011 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1011 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020956d) 27 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1011

private def moves1012 : List LeafMove := [
]

private theorem ok1012 : verifySharpSlice 4 9 0x52663 27 18 9 []
    moves1012 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1012 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x52663) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x52663 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1012

private def moves1013 : List LeafMove := [
]

private theorem ok1013 : verifySharpSlice 4 9 0x100aa63 27 18 9 []
    moves1013 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1013 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100aa63) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100aa63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1013

private def moves1014 : List LeafMove := [
]

private theorem ok1014 : verifySharpSlice 4 9 0x30916d 27 17 9 []
    moves1014 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1014 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x30916d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x30916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1014

private def moves1015 : List LeafMove := [
]

private theorem ok1015 : verifySharpSlice 4 9 0x810086a3 27 18 9 []
    moves1015 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1015 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x810086a3) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x810086a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1015

private def moves1016 : List LeafMove := [
]

private theorem ok1016 : verifySharpSlice 4 9 0x1022452d 27 17 9 []
    moves1016 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked1016 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1022452d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1022452d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok1016

end IndependentCoreLight
