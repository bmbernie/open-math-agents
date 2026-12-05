import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0061 : List LeafMove := [
  ⟨0x7e07e38e38, 0xe09c0f17887f038000, 10005, 0x8697543bac210⟩,
  ⟨0x7e07e38e19, 0x649c0f17887f038000, 4473, 0x8643975bac021⟩,
  ⟨0x7e07e38e0b, 0x2c9c0f17887f038000, 7163, 0x8639754bac102⟩,
  ⟨0x7e07e38e07, 0x1c9c0f17887f038000, 10004, 0x8697543bac210⟩,
]

private theorem ok0061 : verifySharpSlice 6 7 0x106d 27 21 7 []
    moves0061 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0061 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x106d) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0061

private def moves0062 : List LeafMove := [
]

private theorem ok0062 : verifySharpSlice 6 7 0x56d 27 20 7 []
    moves0062 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0062 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x56d) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x56d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0062

private def moves0063 : List LeafMove := [
  ⟨0x7e07e38e38, 0x4e09c0f07887f038000, 8234, 0x867543acb9210⟩,
]

private theorem ok0063 : verifySharpSlice 6 7 0x2104d 27 21 7 []
    moves0063 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0063 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2104d) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2104d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0063

private def moves0064 : List LeafMove := [
]

private theorem ok0064 : verifySharpSlice 6 7 0x852d 27 20 7 []
    moves0064 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0064 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x852d) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0064

private def moves0065 : List LeafMove := [
  ⟨0x7e38e071f9, 0xe48390e7878f038000, 12294, 0x687ba543c0921⟩,
  ⟨0x7e38e071db, 0x6c8390e7878f038000, 12438, 0x687cba4310952⟩,
  ⟨0x7e38e071cf, 0x3c8390e7878f038000, 12671, 0x687bac3921054⟩,
]

private theorem ok0065 : verifySharpSlice 6 7 0x108b 27 22 7 []
    moves0065 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0065 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x108b) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x108b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0065

private def moves0066 : List LeafMove := [
]

private theorem ok0066 : verifySharpSlice 6 7 0x10008b 27 22 7 []
    moves0066 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0066 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10008b) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10008b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0066

private def moves0067 : List LeafMove := [
  ⟨0x7e38e381c7, 0x41c438f07878f038000, 12447, 0x687cb543a9210⟩,
]

private theorem ok0067 : verifySharpSlice 6 7 0x2084b 27 21 7 []
    moves0067 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0067 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2084b) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0067

private def moves0068 : List LeafMove := [
  ⟨0x7e07e07e38, 0xe03c10f7887f038000, 12022, 0x6789a543bc210⟩,
  ⟨0x7e07e07e19, 0x643c10f7887f038000, 12049, 0x6789a43b0c521⟩,
  ⟨0x7e07e07e0b, 0x2c3c10f7887f038000, 12049, 0x7698b10a3c254⟩,
  ⟨0x7e07e07e07, 0x1c3c10f7887f038000, 12022, 0x7698b210ac543⟩,
]

private theorem ok0068 : verifySharpSlice 6 7 0x4ad 27 21 7 []
    moves0068 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0068 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x4ad) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x4ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0068

private def moves0069 : List LeafMove := [
  ⟨0x7e07e38e07, 0x81c3c0f13887f038000, 5644, 0x6897c543ba210⟩,
]

private theorem ok0069 : verifySharpSlice 6 7 0x40465 27 21 7 []
    moves0069 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0069 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x40465) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x40465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0069

private def moves0070 : List LeafMove := [
  ⟨0x371c8ecd23, 0x28c3a0d9a35cb818000, 12119, 0x6798cba254310⟩,
  ⟨0x371c8ec723, 0x28c2e0d9a35cb818000, 12120, 0x6798cab324510⟩,
  ⟨0x371c8dcb23, 0x28c360b9a35cb818000, 12120, 0x6798cba324510⟩,
]

private theorem ok0070 : verifySharpSlice 6 7 0x10473 27 20 7 []
    moves0070 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0070 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10473) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0070

private def moves0071 : List LeafMove := [
]

private theorem ok0071 : verifySharpSlice 6 7 0x2a3 27 22 7 []
    moves0071 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0071 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2a3) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0071

private def moves0072 : List LeafMove := [
]

private theorem ok0072 : verifySharpSlice 6 7 0x6a3 27 21 7 []
    moves0072 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0072 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x6a3) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x6a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0072

private def moves0073 : List LeafMove := [
]

private theorem ok0073 : verifySharpSlice 6 7 0x86a3 27 20 7 []
    moves0073 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0073 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x86a3) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x86a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0073

private def moves0074 : List LeafMove := [
  ⟨0x7e07e07e39, 0xe43c40f3887f038000, 9482, 0x8679abc543021⟩,
  ⟨0x7e07e07e1b, 0x6c3c40f3887f038000, 9320, 0x9687ab4310c52⟩,
  ⟨0x7e07e07e0f, 0x3c3c40f3887f038000, 9482, 0x7986bac210354⟩,
]

private theorem ok0074 : verifySharpSlice 6 7 0x625 27 22 7 []
    moves0074 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0074 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x625) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0074

private def moves0076 : List LeafMove := [
  ⟨0x7e38e071f8, 0xe043e0e7878f038000, 10517, 0x6a798b543c210⟩,
  ⟨0x7e38e071d9, 0x6443e0e7878f038000, 10593, 0x6a798b430c521⟩,
  ⟨0x7e38e071cb, 0x2c43e0e7878f038000, 10722, 0x6a798b310c542⟩,
  ⟨0x7e38e071c7, 0x1c43e0e7878f038000, 10821, 0x6a798b210c543⟩,
]

private theorem ok0076 : verifySharpSlice 6 7 0xb0b 27 21 7 []
    moves0076 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0076 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0xb0b) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0xb0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0076

private def moves0077 : List LeafMove := [
]

private theorem ok0077 : verifySharpSlice 6 7 0x8400d 27 22 7 []
    moves0077 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0077 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8400d) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8400d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0077

end IndependentCoreLight
