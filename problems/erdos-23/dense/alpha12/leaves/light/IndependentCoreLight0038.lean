import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0511 : List LeafMove := [
]

private theorem ok0511 : verifySharpSlice 4 9 0x20244623 26 17 9 []
    moves0511 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0511 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20244623) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20244623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0511

private def moves0512 : List LeafMove := [
]

private theorem ok0512 : verifySharpSlice 4 9 0x80000c52d 26 17 9 []
    moves0512 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0512 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80000c52d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80000c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0512

private def moves0515 : List LeafMove := [
]

private theorem ok0515 : verifySharpSlice 4 9 0x101156d 26 16 9 []
    moves0515 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0515 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x101156d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x101156d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0515

private def moves0517 : List LeafMove := [
  ⟨0x16866a599, 0x2414c8a1a56ad45840, 10058, 0x645a9218703bc⟩,
]

private theorem ok0517 : verifySharpSlice 4 9 0x52056d 26 16 9 []
    moves0517 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0517 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x52056d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x52056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0517

private def moves0521 : List LeafMove := [
  ⟨0x3c3cccc33, 0x40c418381c4c991f0c0, 4348, 0x432610875cba9⟩,
  ⟨0x3c3c4cc3b, 0x42c418381c44991f0c0, 409, 0x2436c1075b8a9⟩,
  ⟨0x3c34cccb3, 0x40c458381c4c891f0c0, 409, 0x2436b1085c7a9⟩,
  ⟨0x16966ea99, 0x424448341e468d4d840, 7719, 0x3160874529cba⟩,
  ⟨0x16966e699, 0x4244482c1e468d4d840, 2001, 0x2163048759acb⟩,
  ⟨0x16966ae99, 0x4244483c1a468d4d840, 7719, 0x316087452acb9⟩,
  ⟨0x169666e99, 0x4244483c16468d4d840, 2001, 0x216304875a9cb⟩,
]

private theorem ok0521 : verifySharpSlice 4 9 0x101008525 26 18 9 []
    moves0521 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0521 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x101008525) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x101008525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0521

end IndependentCoreLight
