import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0408 : List LeafMove := [
  ⟨0x3c33ccc5, 0x540e2191c43a764c00, 5216, 0x2486307591abc⟩,
  ⟨0x3c33ccc3, 0x4c0e2191c43a764c00, 756, 0x4863210759acb⟩,
  ⟨0x3c33cc5c, 0x700aa191c43a764c00, 5216, 0x2486307591acb⟩,
  ⟨0x3c33cc5a, 0x680aa191c43a764c00, 757, 0x4863210759acb⟩,
  ⟨0x3c33cc59, 0x640aa191c43a764c00, 8539, 0x48632759a1cb⟩,
  ⟨0x3c33cc56, 0x580aa191c43a764c00, 6196, 0x2486109753acb⟩,
  ⟨0x3c33cc53, 0x4c0aa191c43a764c00, 1490, 0x4086219753acb⟩,
  ⟨0x3c33cc3c, 0x7009a191c43a764c00, 756, 0x4863210759abc⟩,
  ⟨0x3c33cc35, 0x5409a191c43a764c00, 1490, 0x4086219753abc⟩,
]

private theorem ok0408 : verifySharpSlice 4 9 0x1028452d 26 16 9 []
    moves0408 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0408 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1028452d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1028452d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0408

private def moves0411 : List LeafMove := [
]

private theorem ok0411 : verifySharpSlice 4 9 0x1021096d 26 16 9 []
    moves0411 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0411 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1021096d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1021096d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0411

private def moves0412 : List LeafMove := [
  ⟨0x16929cc63, 0xc0b1389ca9854d840, 8310, 0x574a9308621bc⟩,
]

private theorem ok0412 : verifySharpSlice 4 9 0x24a6a5 26 16 9 []
    moves0412 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0412 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x24a6a5) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x24a6a5 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0412

private def moves0413 : List LeafMove := [
]

private theorem ok0413 : verifySharpSlice 4 9 0x44a665 26 16 9 []
    moves0413 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0413 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x44a665) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x44a665 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0413

end IndependentCoreLight
