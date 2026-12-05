import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0088 : List LeafMove := [
  ⟨0x7607e07e38, 0xe23c10f7887b038000, 7560, 0x6a8b9743c5210⟩,
  ⟨0x7607e07e29, 0xa63c10f7887b038000, 7614, 0x6a87b93045c21⟩,
  ⟨0x7607e07e23, 0x8e3c10f7887b038000, 7683, 0x6a87b910c4352⟩,
  ⟨0x372372372c, 0xb22e1475ca3b818000, 7683, 0x7b96a832c1054⟩,
  ⟨0x3723723725, 0x962e1475ca3b818000, 7614, 0x7b96a80215c43⟩,
  ⟨0x3723723723, 0x8e2e1475ca3b818000, 7560, 0x7b9a8610c5432⟩,
]

private theorem ok0088 : verifySharpSlice 6 7 0x44ad 27 20 7 []
    moves0088 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0088 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x44ad) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x44ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0088

private def moves0089 : List LeafMove := [
  ⟨0x7e381f81d8, 0x16283c708778f038000, 4344, 0x6b9a87435c210⟩,
  ⟨0x7e381f80f8, 0x1e281c708778f038000, 7043, 0x69a78b543c102⟩,
  ⟨0x7e381d81f8, 0x1e283c308778f038000, 7069, 0x6b987a43c5210⟩,
  ⟨0x7e380f81f8, 0x1e283c708378f038000, 7043, 0x6ba879543c102⟩,
  ⟨0x7e181f81f8, 0x1e283c708758f038000, 3850, 0x69ba7438c5210⟩,
  ⟨0x76381f81f8, 0x1e283c708778b038000, 3850, 0x6b9a8437c5210⟩,
  ⟨0x371c8dc8ec, 0x1b291c38a35cb818000, 6976, 0xb96a87c325410⟩,
  ⟨0x371c8dc8dc, 0x17291c38a35cb818000, 9643, 0x6a87b9432c105⟩,
]

private theorem ok0089 : verifySharpSlice 6 7 0xd213 27 20 7 []
    moves0089 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0089 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0xd213) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0xd213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0089

private def moves0090 : List LeafMove := [
]

private theorem ok0090 : verifySharpSlice 6 7 0x10713 27 20 7 []
    moves0090 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0090 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10713) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10713 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0090

private def moves0091 : List LeafMove := [
  ⟨0x7e03e38707, 0x21c8e0f17883f038000, 12057, 0x6789cba435102⟩,
  ⟨0x7607e38e07, 0x21c9c0f17887b038000, 10422, 0x8697cba432105⟩,
  ⟨0x372372c723, 0x28c8e0d95ca3b818000, 12057, 0x8769cab324105⟩,
]

private theorem ok0091 : verifySharpSlice 6 7 0x1106d 27 20 7 []
    moves0091 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0091 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1106d) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0091

private def moves0092 : List LeafMove := [
  ⟨0x7e07e381c7, 0x101e038717887f038000, 6953, 0x97a86210cb543⟩,
  ⟨0x7e07e199a6, 0x109a130337887f038000, 248, 0xa9786215cb043⟩,
  ⟨0x7e07e0bd34, 0x10d21a0177887f038000, 248, 0xa8697542cb310⟩,
  ⟨0x7e07e07e38, 0x10e21c00f7887f038000, 6953, 0x86a97543cb210⟩,
]

private theorem ok0092 : verifySharpSlice 6 7 0x8402d 27 21 7 []
    moves0092 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0092 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8402d) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8402d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0092

end IndependentCoreLight
