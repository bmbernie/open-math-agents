import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0726 : List LeafMove := [
  ⟨0x34835acc3, 0x8c0e0392a45c6c50c0, 11200, 0x4529837610cba⟩,
  ⟨0x30c33ccc3, 0x8c0e0392c43c6e40c0, 11216, 0x4678932105cba⟩,
]

private theorem ok0726 : verifySharpSlice 4 9 0x2020c933 26 16 9 []
    moves0726 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0726 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020c933) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020c933 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0726

private def moves0756 : List LeafMove := [
]

private theorem ok0756 : verifySharpSlice 4 9 0x509265 26 17 9 []
    moves0756 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0756 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x509265) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x509265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0756

private def moves0762 : List LeafMove := [
  ⟨0x3c3ccc331, 0x8501a064c1cb91f0c0, 10885, 0x6405198732bac⟩,
  ⟨0x3c3ccc313, 0x8d00a064c1cb91f0c0, 12564, 0x5460781329acb⟩,
  ⟨0x3c3ccc133, 0x8d01a024c1cb91f0c0, 12564, 0x5640791328bca⟩,
  ⟨0x3c3cc4393, 0x8d04a06441cb91f0c0, 9571, 0x564182379bac⟩,
  ⟨0x3c3cc4333, 0x8d01a06441cb91f0c0, 10790, 0x465102873a9bc⟩,
  ⟨0x3c3c4c933, 0x8d01a124c14b91f0c0, 9571, 0x546192378abc⟩,
  ⟨0x3c3c4c333, 0x8d01a064c14b91f0c0, 10790, 0x645102973b8ac⟩,
  ⟨0x3c34cc333, 0x8d01a064c1ca91f0c0, 10755, 0x645102983ba7c⟩,
  ⟨0x3c1ccc333, 0x8d01a064c1cb90f0c0, 7759, 0x541893276cba⟩,
  ⟨0x3c1cc6393, 0x8d04a06461cb90f0c0, 7775, 0x541389276cab⟩,
  ⟨0x343ccc339, 0xa501a064c1cb91d0c0, 12191, 0x641983527cba⟩,
  ⟨0x343ccc333, 0x8d01a064c1cb91d0c0, 9492, 0x1064985723bac⟩,
  ⟨0x1696a6599, 0xa504a0a461aad4d840, 7775, 0x563298174cba⟩,
  ⟨0x169666999, 0xa504a124616ad4d840, 7759, 0x563982174cab⟩,
]

private theorem ok0762 : verifySharpSlice 4 9 0x2408106d 26 17 9 []
    moves0762 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0762 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2408106d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2408106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0762

private def moves0764 : List LeafMove := [
  ⟨0x3cc3c3c34, 0x5221c19038c46e70c0, 10828, 0x426510a89b73c⟩,
  ⟨0x3cc3c3c1c, 0x7220c19038c46e70c0, 1368, 0x432a796085bc1⟩,
  ⟨0x3cc3c343c, 0x7221c09038c46e70c0, 60, 0x249b3710586ac⟩,
  ⟨0x3cc3c1c3c, 0x7221c19018c46e70c0, 722, 0x432a8b70659c1⟩,
  ⟨0x3cc343c3c, 0x7221c19038446e70c0, 60, 0x24973b106a58c⟩,
  ⟨0x3cc1c3c3c, 0x7221c19038c42e70c0, 1368, 0x4328b950a67c1⟩,
  ⟨0x3c43c3c3c, 0x7221c19038c46a70c0, 1470, 0x42b3a851079c6⟩,
  ⟨0x34c3c3c3c, 0x7221c19038c46e50c0, 1470, 0x42738a610b9c5⟩,
  ⟨0x16696969a, 0x6a24c0d098652b5840, 2, 0x129b7043a865c⟩,
  ⟨0x166969696, 0x5a24c0d098652b5840, 775, 0x2149b70a8653c⟩,
]

private theorem ok0764 : verifySharpSlice 4 9 0x18904213 26 17 9 []
    moves0764 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0764 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x18904213) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x18904213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0764

end IndependentCoreLight
