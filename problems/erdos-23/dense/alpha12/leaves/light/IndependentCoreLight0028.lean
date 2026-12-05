import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0383 : List LeafMove := [
  ⟨0x3c3c3cccc, 0x1300e0390c83991f0c0, 2950, 0x3264875910bac⟩,
]

private theorem ok0383 : verifySharpSlice 4 9 0x4020c225 26 18 9 []
    moves0383 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0383 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4020c225) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4020c225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0383

private def moves0403 : List LeafMove := [
]

private theorem ok0403 : verifySharpSlice 4 9 0x8c52d 26 17 9 []
    moves0403 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0403 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8c52d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0403

private def moves0404 : List LeafMove := [
]

private theorem ok0404 : verifySharpSlice 4 9 0x28452d 26 17 9 []
    moves0404 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0404 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x28452d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x28452d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0404

private def moves0405 : List LeafMove := [
  ⟨0x3c33ccc3, 0xc0e2391c43a764c00, 11269, 0x684a9107532bc⟩,
  ⟨0x3c33cc5a, 0x280aa391c43a764c00, 11953, 0x8647a953120bc⟩,
  ⟨0x3c33cc3c, 0x3009a391c43a764c00, 11269, 0x8647532a910bc⟩,
]

private theorem ok0405 : verifySharpSlice 4 9 0x28c52d 26 16 9 []
    moves0405 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0405 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x28c52d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x28c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0405

private def moves0407 : List LeafMove := [
]

private theorem ok0407 : verifySharpSlice 4 9 0x10241265 26 17 9 []
    moves0407 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0407 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10241265) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10241265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0407

end IndependentCoreLight
