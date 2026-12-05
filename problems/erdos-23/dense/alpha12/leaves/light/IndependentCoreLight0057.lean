import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0848 : List LeafMove := [
  ⟨0x3c3c33cc4, 0x410260382383b91f0c0, 10288, 0x6475231089bac⟩,
  ⟨0x3c3c33c4c, 0x430220382383b91f0c0, 12563, 0x4572638109cab⟩,
  ⟨0x3c3c334cc, 0x430260282383b91f0c0, 12563, 0x6572438109cba⟩,
  ⟨0x3c3c31ccc, 0x430260382183b91f0c0, 13316, 0x73264580bac19⟩,
  ⟨0x3c3c13ccc, 0x430260382381b91f0c0, 10836, 0x57326401bac89⟩,
  ⟨0x3c3c13cc6, 0x418260382381b91f0c0, 10307, 0x647523109bac8⟩,
  ⟨0x3c3493cc6, 0x418260382389a91f0c0, 5381, 0x2645318079cba⟩,
  ⟨0x3c3433ccc, 0x430260382383a91f0c0, 5360, 0x2645381079bac⟩,
  ⟨0x3c1c33ccc, 0x430260382383b90f0c0, 10787, 0x75432086bc19a⟩,
  ⟨0x3c1c33c6c, 0x430230382383b90f0c0, 9595, 0x2457318609bca⟩,
  ⟨0x343c39ccc, 0x430260382983b91d0c0, 6430, 0x6427380591cba⟩,
  ⟨0x343c33ccc, 0x430260382383b91d0c0, 5406, 0x2647310859bac⟩,
  ⟨0x169699a66, 0x418230342989ad4d840, 9595, 0x1657238409acb⟩,
  ⟨0x169699666, 0x4182302c2989ad4d840, 10787, 0x75621084ac39b⟩,
]

private theorem ok0848 : verifySharpSlice 4 9 0x100808a2d 26 17 9 []
    moves0848 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0848 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100808a2d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100808a2d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0848

private def moves0850 : List LeafMove := [
]

private theorem ok0850 : verifySharpSlice 4 9 0x400884a0b 26 17 9 []
    moves0850 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0850 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x400884a0b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x400884a0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0850

private def moves0852 : List LeafMove := [
  ⟨0x3cc3c33c4, 0x10100e207438c46e70c0, 8322, 0x842106597a3bc⟩,
  ⟨0x3cc3c334c, 0x10300a207438c46e70c0, 8312, 0x842106597a3cb⟩,
  ⟨0x3cc3c31cc, 0x10300e203438c46e70c0, 6062, 0x324809765cab1⟩,
  ⟨0x3cc3c31c6, 0x10180e203438c46e70c0, 7805, 0x2483109765acb⟩,
  ⟨0x3cc3c13cc, 0x10300e207418c46e70c0, 6718, 0x3248a6705b9c1⟩,
  ⟨0x3cc3439c6, 0x10180e213438446e70c0, 293, 0x241a3097865bc⟩,
  ⟨0x3cc3433cc, 0x10300e207438446e70c0, 36, 0x243a9710865bc⟩,
  ⟨0x3cc1c33cc, 0x10300e207438c42e70c0, 6718, 0x3248a5906b7c1⟩,
  ⟨0x3c43c33cc, 0x10300e207438c46a70c0, 7699, 0x2483a910756cb⟩,
  ⟨0x34c3c33cc, 0x10300e207438c46e50c0, 7699, 0x2483a710965cb⟩,
  ⟨0x1669699a6, 0x10180d213498652b5840, 10951, 0x18243a97065bc⟩,
  ⟨0x166969966, 0x10180b213498652b5840, 8186, 0x218a497650b3c⟩,
]

private theorem ok0852 : verifySharpSlice 4 9 0x400285213 26 17 9 []
    moves0852 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0852 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x400285213) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x400285213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0852

private def moves0853 : List LeafMove := [
]

private theorem ok0853 : verifySharpSlice 4 9 0x8000a4a0b 26 17 9 []
    moves0853 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0853 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8000a4a0b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8000a4a0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0853

end IndependentCoreLight
