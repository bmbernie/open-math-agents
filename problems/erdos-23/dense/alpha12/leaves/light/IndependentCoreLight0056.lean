import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0840 : List LeafMove := [
  ⟨0x3c33c3ccc, 0x23026039031c471f0c0, 5562, 0x324576108cb9a⟩,
  ⟨0x3c334bccc, 0x230260390b14471f0c0, 5195, 0x234597610cba8⟩,
  ⟨0x3c31c3cce, 0x23826039031c431f0c0, 9090, 0x32540c816ba97⟩,
  ⟨0x3c13c3cec, 0x23027039031c470f0c0, 9090, 0x32540b817ca96⟩,
  ⟨0x1699a5e66, 0x2182303d051a534d840, 7784, 0x215876034acb9⟩,
  ⟨0x169969e66, 0x2182303d0916534d840, 8934, 0x21503876a4cb9⟩,
]

private theorem ok0840 : verifySharpSlice 4 9 0x8080c055 26 18 9 []
    moves0840 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0840 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8080c055) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8080c055 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0840

private def moves0841 : List LeafMove := [
]

private theorem ok0841 : verifySharpSlice 4 9 0x800080625 26 19 9 []
    moves0841 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0841 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800080625) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800080625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0841

private def moves0843 : List LeafMove := [
  ⟨0x3ccc3c333, 0x10c11c070c8338e70c0, 7793, 0x1046593287cba⟩,
  ⟨0x3ccc34b33, 0x10c11c17048338e70c0, 9336, 0x10428a6537cb9⟩,
  ⟨0x3c4c3c33b, 0x12c11c070c8338a70c0, 9228, 0x1049c52783b6a⟩,
  ⟨0x34cc3c3b3, 0x10c15c070c8338e50c0, 9228, 0x1049b62783c5a⟩,
]

private theorem ok0843 : verifySharpSlice 4 9 0x4050420b 26 18 9 []
    moves0843 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0843 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4050420b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4050420b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0843

private def moves0845 : List LeafMove := [
]

private theorem ok0845 : verifySharpSlice 4 9 0x8001002a3 26 19 9 []
    moves0845 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0845 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8001002a3) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8001002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0845

private def moves0846 : List LeafMove := [
]

private theorem ok0846 : verifySharpSlice 4 9 0x80001520b 26 18 9 []
    moves0846 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0846 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80001520b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80001520b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0846

private def moves0847 : List LeafMove := [
]

private theorem ok0847 : verifySharpSlice 4 9 0x4054404b 26 17 9 []
    moves0847 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0847 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4054404b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4054404b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0847

end IndependentCoreLight
