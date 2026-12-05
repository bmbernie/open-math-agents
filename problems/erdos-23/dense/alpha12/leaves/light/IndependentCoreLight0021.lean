import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0307 : List LeafMove := [
  ⟨0x33c3ccc3, 0x4c0e0392c13d89cc00, 11068, 0x4532109786cba⟩,
  ⟨0x33c3cc5a, 0x680a8392c13d89cc00, 11069, 0x4532109786cba⟩,
  ⟨0x33c3cc3c, 0x70098392c13d89cc00, 11068, 0x4532109786bca⟩,
  ⟨0x33c3c5ca, 0x680e02b2c13d89cc00, 11069, 0x4532109786cab⟩,
  ⟨0x33c3c5ac, 0x700d02b2c13d89cc00, 11069, 0x4532109786bac⟩,
  ⟨0x33c3c3cc, 0x700e0272c13d89cc00, 11068, 0x4532109786acb⟩,
]

private theorem ok0307 : verifySharpSlice 4 9 0x1020c873 26 16 9 []
    moves0307 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0307 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020c873) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020c873 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0307

private def moves0308 : List LeafMove := [
]

private theorem ok0308 : verifySharpSlice 4 9 0x10713 26 19 9 []
    moves0308 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0308 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10713) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10713 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0308

private def moves0309 : List LeafMove := [
]

private theorem ok0309 : verifySharpSlice 4 9 0x208b0d 26 18 9 []
    moves0309 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0309 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208b0d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208b0d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0309

private def moves0310 : List LeafMove := [
  ⟨0x3c3c33ccc, 0x700e0388323991f0c0, 6407, 0x4325761089cba⟩,
  ⟨0x169699ea6, 0x580d03c89298d4d840, 478, 0x3415072a6c8b9⟩,
  ⟨0x169699e6a, 0x680b03c89298d4d840, 478, 0x3415072a6b8c9⟩,
  ⟨0x169699e66, 0x580b03c89298d4d840, 6731, 0x4215307a68cb9⟩,
  ⟨0x169699ae6, 0x580f03489298d4d840, 478, 0x3415072b6c8a9⟩,
  ⟨0x169699a6e, 0x780b03489298d4d840, 478, 0x3415072c6b8a9⟩,
  ⟨0x1696996ea, 0x680f02c89298d4d840, 478, 0x3415072b6a8c9⟩,
  ⟨0x1696996e6, 0x580f02c89298d4d840, 6731, 0x4215307b68ca9⟩,
  ⟨0x1696996ae, 0x780d02c89298d4d840, 478, 0x3415072c6a8b9⟩,
  ⟨0x16969966e, 0x780b02c89298d4d840, 6731, 0x4215307c68ba9⟩,
]

private theorem ok0310 : verifySharpSlice 4 9 0x1020a0a5 26 18 9 []
    moves0310 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0310 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020a0a5) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020a0a5 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0310

private def moves0311 : List LeafMove := [
]

private theorem ok0311 : verifySharpSlice 4 9 0x10208b0d 26 17 9 []
    moves0311 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0311 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208b0d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208b0d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0311

private def moves0312 : List LeafMove := [
  ⟨0x3c3ccc3dc, 0x30068464c1cb91f0c0, 4017, 0x3264507ba198c⟩,
  ⟨0x3c3ccc3d6, 0x18068464c1cb91f0c0, 3805, 0x26435107ab98c⟩,
  ⟨0x3c3ccc3d5, 0x14068464c1cb91f0c0, 2717, 0x26430571a98bc⟩,
  ⟨0x3c3ccc3d3, 0xc068464c1cb91f0c0, 13230, 0x5326407198bac⟩,
  ⟨0x3c3ccc3cd, 0x34060464c1cb91f0c0, 4017, 0x3264507ca198b⟩,
  ⟨0x3c3ccc3c7, 0x1c060464c1cb91f0c0, 3804, 0x26435107ac98b⟩,
  ⟨0x3c3ccc37c, 0x30038464c1cb91f0c0, 3804, 0x26435107ab98c⟩,
  ⟨0x3c3ccc379, 0x24038464c1cb91f0c0, 5711, 0x26450317a98bc⟩,
  ⟨0x3c3ccc375, 0x14038464c1cb91f0c0, 3808, 0x26405317ab98c⟩,
  ⟨0x3c3ccc373, 0xc038464c1cb91f0c0, 5712, 0x26451037ab98c⟩,
  ⟨0x3c3ccc35e, 0x38028464c1cb91f0c0, 3805, 0x26435017ac98b⟩,
  ⟨0x3c3ccc35d, 0x34028464c1cb91f0c0, 2717, 0x26430571a98cb⟩,
  ⟨0x3c3ccc35b, 0x2c028464c1cb91f0c0, 5711, 0x36450217a98cb⟩,
  ⟨0x3c3ccc357, 0x1c028464c1cb91f0c0, 3808, 0x26405317ac98b⟩,
  ⟨0x3c3ccc33d, 0x34018464c1cb91f0c0, 13230, 0x5326407198cab⟩,
  ⟨0x3c3ccc337, 0x1c018464c1cb91f0c0, 5712, 0x26451037ac98b⟩,
]

private theorem ok0312 : verifySharpSlice 4 9 0x1106d 26 19 9 []
    moves0312 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0312 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1106d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0312

private def moves0313 : List LeafMove := [
  ⟨0x3cc333ccc, 0x300e0384323c6e70c0, 7434, 0x4326571098bac⟩,
  ⟨0x3cc333cc5, 0x140e0384323c6e70c0, 10688, 0x4206537198bac⟩,
  ⟨0x3cc333cc3, 0xc0e0384323c6e70c0, 13261, 0x4651073298bac⟩,
]

private theorem ok0313 : verifySharpSlice 4 9 0x2090b3 26 18 9 []
    moves0313 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0313 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2090b3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2090b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0313

end IndependentCoreLight
