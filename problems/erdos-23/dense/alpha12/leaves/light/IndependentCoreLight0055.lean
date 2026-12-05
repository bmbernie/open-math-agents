import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0798 : List LeafMove := [
  ⟨0x3c3c3ccc4, 0x410860981c23b91f0c0, 2712, 0x264385710a9bc⟩,
  ⟨0x3c3c3cc4c, 0x430820981c23b91f0c0, 2712, 0x264385710a9cb⟩,
  ⟨0x3c3c3c4cc, 0x430860881c23b91f0c0, 2697, 0x2843657109cba⟩,
  ⟨0x3c3c34ccc, 0x430860981423b91f0c0, 2697, 0x286345710acb9⟩,
  ⟨0x3c3c1cccc, 0x430860981c21b91f0c0, 8969, 0x32564780a9cb1⟩,
  ⟨0x3c3c1ccc6, 0x418860981c21b91f0c0, 3960, 0x236458710a9bc⟩,
  ⟨0x3c3c1cc6c, 0x430830981c21b91f0c0, 3960, 0x236458710a9cb⟩,
  ⟨0x3c3c1cc6a, 0x428830981c21b91f0c0, 4592, 0x64325718cb0a9⟩,
  ⟨0x3c3c1cc66, 0x418830981c21b91f0c0, 5722, 0x264513870a9cb⟩,
  ⟨0x3c343cccc, 0x430860981c23a91f0c0, 2444, 0x286435107a9cb⟩,
  ⟨0x3c1c3cccc, 0x430860981c23b90f0c0, 9023, 0x32584769acb01⟩,
  ⟨0x3c1c3c6cc, 0x4308608c1c23b90f0c0, 3958, 0x2384567109cba⟩,
  ⟨0x343c9cc66, 0x418830981c29b91d0c0, 1424, 0x264831570cba9⟩,
  ⟨0x343c3cccc, 0x430860981c23b91d0c0, 2711, 0x264835710a9cb⟩,
  ⟨0x16969a666, 0x4188308c1a29ad4d840, 3958, 0x128654730acb9⟩,
  ⟨0x169696666, 0x4188308c1629ad4d840, 9023, 0x2158674a9cb03⟩,
]

private theorem ok0798 : verifySharpSlice 4 9 0x1020204ad 26 17 9 []
    moves0798 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0798 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020204ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020204ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0798

private def moves0830 : List LeafMove := [
]

private theorem ok0830 : verifySharpSlice 4 9 0x80e0ad 26 17 9 []
    moves0830 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0830 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80e0ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80e0ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0830

private def moves0836 : List LeafMove := [
]

private theorem ok0836 : verifySharpSlice 4 9 0x80010010d 26 20 9 []
    moves0836 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0836 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80010010d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80010010d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0836

private def moves0837 : List LeafMove := [
]

private theorem ok0837 : verifySharpSlice 4 9 0x80004108b 26 19 9 []
    moves0837 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0837 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80004108b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80004108b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0837

private def moves0838 : List LeafMove := [
  ⟨0x3cccc3333, 0x40c41886231c38e70c0, 12905, 0x410328765cba9⟩,
]

private theorem ok0838 : verifySharpSlice 4 9 0x10102084b 26 18 9 []
    moves0838 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0838 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10102084b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10102084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0838

private def moves0839 : List LeafMove := [
]

private theorem ok0839 : verifySharpSlice 4 9 0x40210400d 26 19 9 []
    moves0839 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0839 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40210400d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40210400d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0839

end IndependentCoreLight
