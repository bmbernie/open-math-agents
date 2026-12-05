import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0865 : List LeafMove := [
  ⟨0x3c3c3c3c4, 0x4100e4064c23b91f0c0, 9286, 0x4652739108abc⟩,
  ⟨0x3c3c3c34c, 0x4300a4064c23b91f0c0, 11468, 0x6524831097acb⟩,
  ⟨0x3c3c3c1cc, 0x4300e4024c23b91f0c0, 4040, 0x324658790cb1a⟩,
  ⟨0x3c3c349cc, 0x4300e4124423b91f0c0, 4490, 0x46235087a1c9b⟩,
  ⟨0x3c3c343cc, 0x4300e4064423b91f0c0, 5362, 0x264538107a9bc⟩,
  ⟨0x3c3c1c3cc, 0x4300e4064c21b91f0c0, 4722, 0x63245970a8bc1⟩,
  ⟨0x3c3c1c3c6, 0x4180e4064c21b91f0c0, 8207, 0x2456013978cab⟩,
  ⟨0x3c343c3cc, 0x4300e4064c23a91f0c0, 5346, 0x246538109a7bc⟩,
  ⟨0x3c1c3c3cc, 0x4300e4064c23b90f0c0, 6392, 0x432589076a1bc⟩,
  ⟨0x3c1c369cc, 0x4300e4124623b90f0c0, 5315, 0x3425890671abc⟩,
  ⟨0x343c9c3c6, 0x4180e4064c29b91d0c0, 721, 0x2461083957acb⟩,
  ⟨0x343c3c3cc, 0x4300e4064c23b91d0c0, 652, 0x2463108957abc⟩,
  ⟨0x1696969a6, 0x4180d4124629ad4d840, 7976, 0x1653284097abc⟩,
  ⟨0x169696966, 0x4180b4124629ad4d840, 6286, 0x216584907a3cb⟩,
]

private theorem ok0865 : verifySharpSlice 4 9 0x1003010ad 26 17 9 []
    moves0865 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0865 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1003010ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1003010ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0865

private def moves0866 : List LeafMove := [
  ⟨0x3c3c3c3cc, 0x10300e4070c83991f0c0, 1329, 0x32a41095867bc⟩,
  ⟨0x3c3c3c1ce, 0x10380e4030c83991f0c0, 4286, 0x3240c981657ab⟩,
  ⟨0x1696969e6, 0x10180f41306898d4d840, 4286, 0x21a0b5638974c⟩,
]

private theorem ok0866 : verifySharpSlice 4 9 0x400304225 26 18 9 []
    moves0866 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0866 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x400304225) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x400304225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0866

private def moves0871 : List LeafMove := [
]

private theorem ok0871 : verifySharpSlice 4 9 0x4800c615 26 17 9 []
    moves0871 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0871 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4800c615) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4800c615 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0871

private def moves0872 : List LeafMove := [
]

private theorem ok0872 : verifySharpSlice 4 9 0x800114223 26 18 9 []
    moves0872 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0872 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800114223) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800114223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0872

end IndependentCoreLight
