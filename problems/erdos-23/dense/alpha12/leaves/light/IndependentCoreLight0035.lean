import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0476 : List LeafMove := [
]

private theorem ok0476 : verifySharpSlice 4 9 0xa4a0b 26 18 9 []
    moves0476 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0476 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xa4a0b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xa4a0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0476

private def moves0478 : List LeafMove := [
]

private theorem ok0478 : verifySharpSlice 4 9 0x309265 26 17 9 []
    moves0478 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0478 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x309265) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x309265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0478

private def moves0479 : List LeafMove := [
  ⟨0x3c3c3c3c4, 0x500e1071c83991f0c0, 1965, 0x4278639510abc⟩,
  ⟨0x3c3c3c34c, 0x700a1071c83991f0c0, 1965, 0x4278639510acb⟩,
  ⟨0x3c3c3c1cc, 0x700e1031c83991f0c0, 2255, 0x4327869501cba⟩,
  ⟨0x3c3c343cc, 0x700e1071483991f0c0, 1682, 0x427386510a9cb⟩,
  ⟨0x3c3c1c3cc, 0x700e1071c81991f0c0, 2979, 0x43276950a8cb1⟩,
  ⟨0x3c343c9cc, 0x700e1131c83891f0c0, 1631, 0x423867950a1cb⟩,
  ⟨0x3c343c3cc, 0x700e1071c83891f0c0, 1857, 0x4238679510acb⟩,
  ⟨0x3c1c3c3cc, 0x700e1071c83990f0c0, 2979, 0x43278590a6cb1⟩,
  ⟨0x343c3c3cc, 0x700e1071c83991d0c0, 1682, 0x427368910a5cb⟩,
  ⟨0x1696969ac, 0x700d11316898d4d840, 145, 0x3472109586cba⟩,
  ⟨0x1696969aa, 0x680d11316898d4d840, 472, 0x3147095862cba⟩,
  ⟨0x1696969a6, 0x580d11316898d4d840, 8612, 0x1473029586cba⟩,
  ⟨0x16969696a, 0x680b11316898d4d840, 8612, 0x1473029586bca⟩,
  ⟨0x169696966, 0x580b11316898d4d840, 5733, 0x2147860953acb⟩,
]

private theorem ok0479 : verifySharpSlice 4 9 0x10244625 26 17 9 []
    moves0479 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0479 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10244625) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10244625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0479

private def moves0483 : List LeafMove := [
  ⟨0x3c3ccc33f, 0x3d01c060c4c391f0c0, 2853, 0x1032964c587ba⟩,
]

private theorem ok0483 : verifySharpSlice 4 9 0x410010d 26 20 9 []
    moves0483 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0483 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x410010d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x410010d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0483

private def moves0484 : List LeafMove := [
  ⟨0x3c3c3cc3f, 0x3e018181c83991f0c0, 2500, 0x13207456cab98⟩,
  ⟨0x3c3c3c5af, 0x3e0500a1c83991f0c0, 2538, 0x12307456cba98⟩,
  ⟨0x3c3c3c3cf, 0x3e060061c83991f0c0, 2500, 0x13207456cba98⟩,
]

private theorem ok0484 : verifySharpSlice 4 9 0x8000625 26 20 9 []
    moves0484 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0484 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8000625) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8000625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0484

private def moves0485 : List LeafMove := [
  ⟨0x3ccc3c33d, 0x34218470c8338e70c0, 5648, 0x324165879cba⟩,
  ⟨0x3ccc3c337, 0x1c218470c8338e70c0, 7005, 0x102483657bac9⟩,
]

private theorem ok0485 : verifySharpSlice 4 9 0x81420b 26 19 9 []
    moves0485 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0485 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x81420b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x81420b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0485

private def moves0487 : List LeafMove := [
  ⟨0x3ccc33c3d, 0x360181823c338e70c0, 5248, 0x32415768abc9⟩,
  ⟨0x3ccc33c37, 0x1e0181823c338e70c0, 6255, 0x102435876ba9c⟩,
  ⟨0x3ccc335ae, 0x3a0500a23c338e70c0, 5247, 0x123405768abc9⟩,
  ⟨0x3ccc335ad, 0x360500a23c338e70c0, 5247, 0x32415768bac9⟩,
  ⟨0x3ccc335ab, 0x2e0500a23c338e70c0, 6253, 0x13425876ab9c⟩,
  ⟨0x3ccc335a7, 0x1e0500a23c338e70c0, 6253, 0x102435876ba9c⟩,
  ⟨0x3ccc333cd, 0x360600623c338e70c0, 5248, 0x32415768bac9⟩,
  ⟨0x3ccc333c7, 0x1e0600623c338e70c0, 6255, 0x102435876ab9c⟩,
]

private theorem ok0487 : verifySharpSlice 4 9 0x8000b0b 26 19 9 []
    moves0487 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0487 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8000b0b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8000b0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0487

end IndependentCoreLight
