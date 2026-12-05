import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0548 : List LeafMove := [
]

private theorem ok0548 : verifySharpSlice 4 9 0x211265 26 18 9 []
    moves0548 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0548 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x211265) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x211265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0548

private def moves0549 : List LeafMove := [
]

private theorem ok0549 : verifySharpSlice 4 9 0x202092a3 26 17 9 []
    moves0549 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0549 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x202092a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x202092a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0549

private def moves0550 : List LeafMove := [
]

private theorem ok0550 : verifySharpSlice 4 9 0x2116ad 26 16 9 []
    moves0550 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0550 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2116ad) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2116ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0550

private def moves0556 : List LeafMove := [
  ⟨0x3c3cc3c3d, 0x3681c19030c391f0c0, 3713, 0x320451b9a867c⟩,
  ⟨0x3c3cc3c37, 0x1e81c19030c391f0c0, 3713, 0x102543a8b976c⟩,
  ⟨0x3c3c5a5ae, 0x3a8540b0a05391f0c0, 3992, 0x231450a8b967c⟩,
  ⟨0x3c3c5a5ad, 0x368540b0a05391f0c0, 3992, 0x320451b9a867c⟩,
  ⟨0x3c3c5a5ab, 0x2e8540b0a05391f0c0, 3992, 0x13542a8b976c⟩,
  ⟨0x3c3c5a5a7, 0x1e8540b0a05391f0c0, 3992, 0x102543b9a876c⟩,
  ⟨0x3c3c3c3cd, 0x36864070c03391f0c0, 3713, 0x320451a8b967c⟩,
  ⟨0x3c3c3c3c7, 0x1e864070c03391f0c0, 3713, 0x102543b9a876c⟩,
]

private theorem ok0556 : verifySharpSlice 4 9 0xa10400d 26 19 9 []
    moves0556 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0556 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xa10400d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xa10400d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0556

private def moves0561 : List LeafMove := [
  ⟨0x3cc3c3cc3, 0x40c0e418438c46e70c0, 5696, 0x3248109576bca⟩,
  ⟨0x3cc3c1ec3, 0x40c0e41c418c46e70c0, 4524, 0x32408a1657b9c⟩,
  ⟨0x3cc343ccb, 0x42c0e418438446e70c0, 155, 0x2349c710568ab⟩,
  ⟨0x16a965ae9, 0x4240f414458652d5840, 225, 0x31089524b67ac⟩,
  ⟨0x1669696e9, 0x4240f40c498652b5840, 2455, 0x2190387b465ca⟩,
]

private theorem ok0561 : verifySharpSlice 4 9 0x100301213 26 18 9 []
    moves0561 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0561 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100301213) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100301213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0561

private def moves0567 : List LeafMove := [
]

private theorem ok0567 : verifySharpSlice 4 9 0x41002a3 26 19 9 []
    moves0567 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0567 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x41002a3) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x41002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0567

private def moves0568 : List LeafMove := [
]

private theorem ok0568 : verifySharpSlice 4 9 0x8024a0b 26 18 9 []
    moves0568 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0568 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8024a0b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8024a0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0568

end IndependentCoreLight
