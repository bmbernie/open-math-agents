import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0639 : List LeafMove := [
  ⟨0x3cc3c3cc3, 0x8c0e419038c86e70c0, 1302, 0x3249105768bca⟩,
  ⟨0x3cc3c1ec3, 0x8c0e41d018c86e70c0, 4525, 0x32408a1567b9c⟩,
  ⟨0x34c3c3ccb, 0xac0e419038c86e50c0, 154, 0x2349c710685ba⟩,
  ⟨0x16a5a5ae9, 0xa40f415058a8ad5840, 201, 0x310592746b8ac⟩,
  ⟨0x1669696e9, 0xa40f40d098692b5840, 2388, 0x21903574b86ca⟩,
]

private theorem ok0639 : verifySharpSlice 4 9 0x20304223 26 18 9 []
    moves0639 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0639 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20304223) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20304223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0639

private def moves0645 : List LeafMove := [
]

private theorem ok0645 : verifySharpSlice 4 9 0x80e08d 26 18 9 []
    moves0645 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0645 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80e08d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80e08d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0645

private def moves0646 : List LeafMove := [
  ⟨0x3c3c3cc3c, 0x13011a181c83391f0c0, 8028, 0x3254106879acb⟩,
  ⟨0x3c3c1ce3c, 0x13011a1c1c81391f0c0, 8685, 0x3254017a6c98b⟩,
  ⟨0x3c1c3cc3e, 0x13811a181c83390f0c0, 13009, 0x53240c1879ab6⟩,
  ⟨0x349c3ccb6, 0x11815a181c83394d0c0, 118, 0x2341860b579ac⟩,
  ⟨0x343c3ccbc, 0x13015a181c83391d0c0, 349, 0x234681075bac9⟩,
  ⟨0x169a5ea96, 0x11814a141e85354d840, 8020, 0x1352806479acb⟩,
  ⟨0x16969e696, 0x11814a0c1e892d4d840, 8027, 0x2153806479acb⟩,
]

private theorem ok0646 : verifySharpSlice 4 9 0x4048060d 26 18 9 []
    moves0646 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0646 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4048060d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4048060d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0646

private def moves0647 : List LeafMove := [
]

private theorem ok0647 : verifySharpSlice 4 9 0x800010713 26 18 9 []
    moves0647 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0647 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800010713) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800010713 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0647

private def moves0648 : List LeafMove := [
]

private theorem ok0648 : verifySharpSlice 4 9 0x40216053 26 17 9 []
    moves0648 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0648 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40216053) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40216053 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0648

end IndependentCoreLight
