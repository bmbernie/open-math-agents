import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0858 : List LeafMove := [
  ⟨0x3c3c3c3c4, 0x10100e4070c23b91f0c0, 12374, 0x5429710a683bc⟩,
  ⟨0x3c3c3c34c, 0x10300a4070c23b91f0c0, 12584, 0x542971086a3cb⟩,
  ⟨0x3c3c3c1cc, 0x10300e4030c23b91f0c0, 7054, 0x324590867acb1⟩,
  ⟨0x3c3c3c1c6, 0x10180e4030c23b91f0c0, 8477, 0x2451039687acb⟩,
  ⟨0x3c3c349c6, 0x10180e4130423b91f0c0, 7771, 0x245a1830679bc⟩,
  ⟨0x3c3c343cc, 0x10300e4070423b91f0c0, 7758, 0x245a381067bc9⟩,
  ⟨0x3c3c1c3cc, 0x10300e4070c21b91f0c0, 6048, 0x4325a6907b8c1⟩,
  ⟨0x3c3c169c6, 0x10180e4130621b91f0c0, 8085, 0x2453a019678cb⟩,
  ⟨0x3c343c3cc, 0x10300e4070c23a91f0c0, 7750, 0x24536a1089bc7⟩,
  ⟨0x3c1c3c3cc, 0x10300e4070c23b90f0c0, 6723, 0x3245a7809b6c1⟩,
  ⟨0x343c969c6, 0x10180e4130629b91d0c0, 297, 0x2413a086579bc⟩,
  ⟨0x343c3c3cc, 0x10300e4070c23b91d0c0, 76, 0x243a8610579bc⟩,
  ⟨0x1696969a6, 0x10180d4130629ad4d840, 10954, 0x152a4386079bc⟩,
  ⟨0x169696966, 0x10180b4130629ad4d840, 8212, 0x215a864790bc3⟩,
]

private theorem ok0858 : verifySharpSlice 4 9 0x4003040ad 26 17 9 []
    moves0858 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0858 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4003040ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4003040ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0858

private def moves0860 : List LeafMove := [
]

private theorem ok0860 : verifySharpSlice 4 9 0x2081002a3 26 18 9 []
    moves0860 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0860 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2081002a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2081002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0860

private def moves0861 : List LeafMove := [
]

private theorem ok0861 : verifySharpSlice 4 9 0x1800d215 26 17 9 []
    moves0861 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0861 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1800d215) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1800d215 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0861

private def moves0862 : List LeafMove := [
]

private theorem ok0862 : verifySharpSlice 4 9 0x808024a0b 26 17 9 []
    moves0862 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0862 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x808024a0b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x808024a0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0862

end IndependentCoreLight
