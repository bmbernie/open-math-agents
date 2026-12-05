import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0220 : List LeafMove := [
  ⟨0x3ccc3cc3c, 0x30118381cc338e70c0, 4711, 0x4328576ba910c⟩,
  ⟨0x3ccc3cc35, 0x14118381cc338e70c0, 4872, 0x42385076ba91c⟩,
  ⟨0x3ccc3cc33, 0xc118381cc338e70c0, 5015, 0x432857610ba9c⟩,
]

private theorem ok0220 : verifySharpSlice 4 9 0x40870b 26 18 9 []
    moves0220 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0220 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40870b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40870b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0220

private def moves0221 : List LeafMove := [
]

private theorem ok0221 : verifySharpSlice 4 9 0x80008400b 26 20 9 []
    moves0221 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0221 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80008400b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80008400b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0221

private def moves0222 : List LeafMove := [
]

private theorem ok0222 : verifySharpSlice 4 9 0x40800084b 26 19 9 []
    moves0222 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0222 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40800084b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40800084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0222

private def moves0223 : List LeafMove := [
]

private theorem ok0223 : verifySharpSlice 4 9 0x800008465 26 19 9 []
    moves0223 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0223 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800008465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800008465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0223

private def moves0224 : List LeafMove := [
  ⟨0x3cc3cccc3, 0x8c0e0381c8c86e70c0, 4457, 0x432756c8ba910⟩,
]

private theorem ok0224 : verifySharpSlice 4 9 0x20208623 26 18 9 []
    moves0224 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0224 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208623) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0224

private def moves0225 : List LeafMove := [
  ⟨0x3cc3cccc3, 0x200c060381c1cc6e70c0, 4460, 0x432765bca9810⟩,
  ⟨0x3cc3ccc5a, 0x2028028381c1cc6e70c0, 4459, 0x432765cba9810⟩,
  ⟨0x3cc3ccc3c, 0x2030018381c1cc6e70c0, 4460, 0x432765cba9810⟩,
]

private theorem ok0225 : verifySharpSlice 4 9 0x800008473 26 18 9 []
    moves0225 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0225 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800008473) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800008473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0225

private def moves0227 : List LeafMove := [
]

private theorem ok0227 : verifySharpSlice 4 9 0x2084d 26 20 9 []
    moves0227 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0227 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2084d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2084d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0227

private def moves0228 : List LeafMove := [
]

private theorem ok0228 : verifySharpSlice 4 9 0x800088b 26 20 9 []
    moves0228 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0228 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800088b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800088b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0228

private def moves0229 : List LeafMove := [
  ⟨0x3cc33cc3d, 0x34218381c2346e70c0, 7643, 0x4325061b87ca9⟩,
  ⟨0x3cc33cc37, 0x1c218381c2346e70c0, 10759, 0x421053687bca9⟩,
]

private theorem ok0229 : verifySharpSlice 4 9 0x808493 26 19 9 []
    moves0229 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0229 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x808493) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x808493 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0229

private def moves0230 : List LeafMove := [
]

private theorem ok0230 : verifySharpSlice 4 9 0x800008455 26 19 9 []
    moves0230 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0230 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800008455) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800008455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0230

private def moves0231 : List LeafMove := [
  ⟨0x3cc33ccc3, 0x10c0e0381c2346e70c0, 7654, 0x432510687cba9⟩,
]

private theorem ok0231 : verifySharpSlice 4 9 0x40208493 26 18 9 []
    moves0231 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0231 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40208493) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40208493 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0231

private def moves0232 : List LeafMove := [
  ⟨0x3c3ccc3cc, 0x30060461c5cb91f0c0, 4675, 0x3246587a910cb⟩,
  ⟨0x3c3ccc3c5, 0x14060461c5cb91f0c0, 4021, 0x24365087a19bc⟩,
  ⟨0x3c3ccc3c3, 0xc060461c5cb91f0c0, 4994, 0x463258710a9bc⟩,
  ⟨0x3c3ccc35c, 0x30028461c5cb91f0c0, 4021, 0x24365087a19cb⟩,
  ⟨0x3c3ccc35a, 0x28028461c5cb91f0c0, 4981, 0x432658710a9cb⟩,
  ⟨0x3c3ccc359, 0x24028461c5cb91f0c0, 4862, 0x46320587a91cb⟩,
  ⟨0x3c3ccc356, 0x18028461c5cb91f0c0, 6023, 0x246510387a9cb⟩,
  ⟨0x3c3ccc355, 0x14028461c5cb91f0c0, 4023, 0x24065387a19cb⟩,
  ⟨0x3c3ccc353, 0xc028461c5cb91f0c0, 7474, 0x426053187a9cb⟩,
  ⟨0x3c3ccc33c, 0x30018461c5cb91f0c0, 4994, 0x463258710a9cb⟩,
  ⟨0x3c3ccc335, 0x14018461c5cb91f0c0, 7474, 0x426053187a9bc⟩,
  ⟨0x3c3ccc333, 0xc018461c5cb91f0c0, 10730, 0x461053287a9cb⟩,
]

private theorem ok0232 : verifySharpSlice 4 9 0x1056d 26 18 9 []
    moves0232 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0232 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1056d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0232

private def moves0233 : List LeafMove := [
  ⟨0x3c3cccc3c, 0x30118381c4cb91f0c0, 6750, 0x4325678a910bc⟩,
  ⟨0x3c3cccc35, 0x14118381c4cb91f0c0, 4643, 0x42365708b1a9c⟩,
  ⟨0x3c3cccc33, 0xc118381c4cb91f0c0, 4836, 0x463257108ba9c⟩,
]

private theorem ok0233 : verifySharpSlice 4 9 0x40852d 26 18 9 []
    moves0233 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0233 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40852d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0233

private def moves0234 : List LeafMove := [
  ⟨0x3c3cccc3c, 0x30818381c4cb91f0c0, 4536, 0x4326758a9b10c⟩,
  ⟨0x3c3cccc35, 0x14818381c4cb91f0c0, 3069, 0x42368750b1a9c⟩,
  ⟨0x3c3cccc33, 0xc818381c4cb91f0c0, 3253, 0x432687510ba9c⟩,
  ⟨0x16966ac9d, 0x34848381a46ad4d840, 5148, 0x324601875b9ac⟩,
  ⟨0x16966ac9b, 0x2c848381a46ad4d840, 5148, 0x314602875ba9c⟩,
  ⟨0x16966ac97, 0x1c848381a46ad4d840, 2467, 0x421630875cba9⟩,
  ⟨0x16966aa9d, 0x34848341a46ad4d840, 5147, 0x314602875bca9⟩,
  ⟨0x16966a69d, 0x348482c1a46ad4d840, 2554, 0x412630875ac9b⟩,
  ⟨0x169666a9d, 0x34848341646ad4d840, 2554, 0x4126308759cab⟩,
]

private theorem ok0234 : verifySharpSlice 4 9 0x200852d 26 18 9 []
    moves0234 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0234 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x200852d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x200852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0234

private def moves0236 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x8c0e0381c4c991f0c0, 6772, 0x324568710cba9⟩,
]

private theorem ok0236 : verifySharpSlice 4 9 0x20208525 26 18 9 []
    moves0236 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0236 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208525) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0236

end IndependentCoreLight
