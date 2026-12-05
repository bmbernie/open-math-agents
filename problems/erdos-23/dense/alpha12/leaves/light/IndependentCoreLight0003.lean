import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0078 : List LeafMove := [
  ⟨0x7e381f8e07, 0x21c3c4710778f038000, 9658, 0x6978c543ab210⟩,
]

private theorem ok0078 : verifySharpSlice 6 7 0x10623 27 21 7 []
    moves0078 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0078 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10623) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0078

private def moves0079 : List LeafMove := [
  ⟨0x7e381f8e07, 0x201c1c0f18778f038000, 9664, 0x6987c543ba210⟩,
  ⟨0x7e381f8666, 0x20980c8f18778f038000, 9661, 0x6987cb435a021⟩,
  ⟨0x7e381f82f4, 0x20d0058f18778f038000, 9661, 0x6987bc543a210⟩,
  ⟨0x7e381f81f8, 0x20e0038f18778f038000, 9664, 0x6987b543ca210⟩,
]

private theorem ok0079 : verifySharpSlice 6 7 0x100073 27 21 7 []
    moves0079 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0079 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x100073) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x100073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0079

private def moves0080 : List LeafMove := [
  ⟨0x372cb13d23, 0x28c3a6266c6cb818000, 10588, 0x6a79852cb3410⟩,
  ⟨0x372cb13b23, 0x28c366266c6cb818000, 10571, 0x6a798532cb104⟩,
  ⟨0x372cb13723, 0x28c2e6266c6cb818000, 10589, 0x6a79832cb5410⟩,
  ⟨0x371c723b23, 0x28c366465c5cb818000, 10590, 0x6a79832cb4510⟩,
  ⟨0x371c723723, 0x28c2e6465c5cb818000, 10572, 0x6a798432cb105⟩,
]

private theorem ok0080 : verifySharpSlice 6 7 0x1070b 27 20 7 []
    moves0080 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0080 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1070b) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1070b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0080

private def moves0081 : List LeafMove := [
  ⟨0x7e07e381f8, 0x4e0438f07887f038000, 11138, 0x678b543a9c210⟩,
]

private theorem ok0081 : verifySharpSlice 6 7 0x2084d 27 21 7 []
    moves0081 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0081 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2084d) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2084d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0081

private def moves0082 : List LeafMove := [
]

private theorem ok0082 : verifySharpSlice 6 7 0x2a63 27 20 7 []
    moves0082 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0082 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2a63) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2a63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0082

private def moves0083 : List LeafMove := [
]

private theorem ok0083 : verifySharpSlice 6 7 0x406a3 27 20 7 []
    moves0083 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0083 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x406a3) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x406a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0083

private def moves0084 : List LeafMove := [
  ⟨0x7e07e18e07, 0x101c3c2317887f038000, 10408, 0x6897cb43a5210⟩,
  ⟨0x7e07638e07, 0x101c3c2715887f038000, 10206, 0x867acb9435210⟩,
  ⟨0x7e03e38e07, 0x101c3c2717883f038000, 7045, 0x68a97c543b102⟩,
  ⟨0x7e03e1ce23, 0x108c3c2397883f038000, 7044, 0x68a97c435b102⟩,
  ⟨0x7607e38e07, 0x101c3c2717887b038000, 10206, 0x869acb7435210⟩,
  ⟨0x372371cb23, 0x108c362395ca3b818000, 10519, 0x86a9732cb4510⟩,
  ⟨0x372371c723, 0x108c2e2395ca3b818000, 10518, 0x86a97432cb105⟩,
]

private theorem ok0084 : verifySharpSlice 6 7 0x8052d 27 20 7 []
    moves0084 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0084 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8052d) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8052d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0084

private def moves0086 : List LeafMove := [
]

private theorem ok0086 : verifySharpSlice 6 7 0x96d 27 20 7 []
    moves0086 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0086 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x96d) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x96d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0086

private def moves0087 : List LeafMove := [
  ⟨0x7e07e07e38, 0xe29c40e7887f038000, 6951, 0xa86b97543c210⟩,
  ⟨0x7e07e07e19, 0x669c40e7887f038000, 7363, 0xa86b97043c215⟩,
  ⟨0x7e07e07e0b, 0x2e9c40e7887f038000, 7363, 0xb97a86310c542⟩,
  ⟨0x7e07e07e07, 0x1e9c40e7887f038000, 6951, 0xb97a86210c543⟩,
]

private theorem ok0087 : verifySharpSlice 6 7 0x520d 27 21 7 []
    moves0087 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0087 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x520d) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x520d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0087

end IndependentCoreLight
