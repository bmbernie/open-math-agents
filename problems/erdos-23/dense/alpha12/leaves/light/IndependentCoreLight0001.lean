import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0045 : List LeafMove := [
  ⟨0x7e07e07e18, 0x10603c40f3887f038000, 7447, 0x9768ab43c5210⟩,
  ⟨0x7e07e07638, 0x10e02c40f3887f038000, 7447, 0x79a86c43b5210⟩,
  ⟨0x7e07e03e38, 0x10e03c4073887f038000, 10315, 0x7986ab543c102⟩,
  ⟨0x7e07e03e1c, 0x10703c4073887f038000, 9631, 0x8679abc432510⟩,
  ⟨0x7e07623e1c, 0x10703c4471887f038000, 6655, 0x6a87cb4395210⟩,
  ⟨0x7e07607e38, 0x10e03c40f1887f038000, 6654, 0x6a87cb4395210⟩,
  ⟨0x7e03e07e38, 0x10e03c40f3883f038000, 9292, 0x97a68cb543102⟩,
  ⟨0x7e03723e1c, 0x10703c4471c83f038000, 6258, 0xa6798bc435210⟩,
  ⟨0x7623723e1c, 0x10703c4471ca3b038000, 6655, 0xa689bc4372510⟩,
  ⟨0x7607e07e38, 0x10e03c40f3887b038000, 6654, 0xa689bc4375210⟩,
  ⟨0x3723723b1c, 0x1070364471ca3b818000, 9631, 0x8a976cb325410⟩,
  ⟨0x372372371c, 0x10702e4471ca3b818000, 10315, 0x978a6c432b105⟩,
]

private theorem ok0045 : verifySharpSlice 6 7 0x80625 26 20 7 []
    moves0045 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0045 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x80625) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x80625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0045

private def moves0046 : List LeafMove := [
]

private theorem ok0046 : verifySharpSlice 6 7 0x1002a3 26 20 7 []
    moves0046 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0046 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1002a3) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0046

private def moves0047 : List LeafMove := [
]

private theorem ok0047 : verifySharpSlice 6 7 0x44b 27 22 7 []
    moves0047 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0047 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x44b) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x44b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0047

private def moves0048 : List LeafMove := [
]

private theorem ok0048 : verifySharpSlice 6 7 0x844b 27 21 7 []
    moves0048 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0048 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x844b) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0048

private def moves0049 : List LeafMove := [
  ⟨0x7e38e381cf, 0x3c438f07878f038000, 8421, 0x637b54ca98210⟩,
]

private theorem ok0049 : verifySharpSlice 6 7 0x84b 27 22 7 []
    moves0049 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0049 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x84b) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x84b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0049

private def moves0050 : List LeafMove := [
]

private theorem ok0050 : verifySharpSlice 6 7 0x10004b 27 22 7 []
    moves0050 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0050 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10004b) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10004b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0050

private def moves0051 : List LeafMove := [
]

private theorem ok0051 : verifySharpSlice 6 7 0x1044b 27 21 7 []
    moves0051 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0051 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1044b) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0051

private def moves0053 : List LeafMove := [
  ⟨0x7e07e38e1b, 0x6c3c0f13887f038000, 3781, 0x64387c95ba102⟩,
  ⟨0x7e07e38e0f, 0x3c3c0f13887f038000, 5605, 0x6837c549ba210⟩,
]

private theorem ok0053 : verifySharpSlice 6 7 0x465 27 22 7 []
    moves0053 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0053 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x465) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0053

private def moves0054 : List LeafMove := [
  ⟨0x7e381f8e19, 0x643c0f18778f038000, 4538, 0x6943875bac021⟩,
  ⟨0x7e381f8e0b, 0x2c3c0f18778f038000, 7257, 0x6938754bac102⟩,
  ⟨0x7e381f8e07, 0x1c3c0f18778f038000, 10089, 0x6987543bac210⟩,
]

private theorem ok0054 : verifySharpSlice 6 7 0x473 27 21 7 []
    moves0054 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0054 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x473) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0054

private def moves0055 : List LeafMove := [
]

private theorem ok0055 : verifySharpSlice 6 7 0x8400b 27 22 7 []
    moves0055 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0055 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8400b) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8400b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0055

private def moves0056 : List LeafMove := [
  ⟨0x7e07e38e38, 0x1e03c0f13887f038000, 2592, 0x6854379cba210⟩,
]

private theorem ok0056 : verifySharpSlice 6 7 0x8465 27 21 7 []
    moves0056 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0056 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8465) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0056

private def moves0057 : List LeafMove := [
]

private theorem ok0057 : verifySharpSlice 6 7 0x8473 27 20 7 []
    moves0057 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0057 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8473) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0057

private def moves0058 : List LeafMove := [
  ⟨0x7e38e071f9, 0xe44390e7878f038000, 11082, 0x67ba543c98021⟩,
  ⟨0x7e38e071db, 0x6c4390e7878f038000, 12149, 0x769ba81043c25⟩,
  ⟨0x7e38e071cf, 0x3c4390e7878f038000, 11082, 0x7698210cba354⟩,
]

private theorem ok0058 : verifySharpSlice 6 7 0x88b 27 22 7 []
    moves0058 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0058 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x88b) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x88b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0058

private def moves0059 : List LeafMove := [
  ⟨0x7e071f8e38, 0x1e03c0f08787f038000, 11299, 0x6798543cba210⟩,
]

private theorem ok0059 : verifySharpSlice 6 7 0x8455 27 21 7 []
    moves0059 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0059 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8455) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0059

end IndependentCoreLight
