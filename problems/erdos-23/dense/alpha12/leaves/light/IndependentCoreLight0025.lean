import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0350 : List LeafMove := [
  ⟨0x3c3cccc3d, 0x34118984c1c391f0c0, 8419, 0x32564018a97cb⟩,
  ⟨0x3c3cccc37, 0x1c118984c1c391f0c0, 3777, 0x2643510bc8a97⟩,
]

private theorem ok0350 : verifySharpSlice 4 9 0x42104d 26 19 9 []
    moves0350 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0350 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x42104d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x42104d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0350

private def moves0351 : List LeafMove := [
  ⟨0x3cc3333cc, 0x700e086432346e70c0, 13248, 0x46510328a97cb⟩,
]

private theorem ok0351 : verifySharpSlice 4 9 0x10221093 26 18 9 []
    moves0351 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0351 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10221093) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10221093 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0351

private def moves0358 : List LeafMove := [
  ⟨0x3c333ccc, 0x300e4581353a764c00, 11284, 0x654a1098732bc⟩,
]

private theorem ok0358 : verifySharpSlice 4 9 0x31056d 26 16 9 []
    moves0358 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0358 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x31056d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x31056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0358

private def moves0359 : List LeafMove := [
  ⟨0x3c3c3cccc, 0x430860381c83991f0c0, 2703, 0x328467510cba9⟩,
]

private theorem ok0359 : verifySharpSlice 4 9 0x102008625 26 18 9 []
    moves0359 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0359 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102008625) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102008625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0359

private def moves0361 : List LeafMove := [
  ⟨0x3c3c3ccc4, 0x500e0990c23b91f0c0, 3965, 0x2436587109bac⟩,
  ⟨0x3c3c3cc4c, 0x700a0990c23b91f0c0, 3965, 0x2436587109cab⟩,
  ⟨0x3c3c3c4cc, 0x700e0890c23b91f0c0, 6337, 0x4235687910cba⟩,
  ⟨0x3c3c34ccc, 0x700e0990423b91f0c0, 4455, 0x4236578acb109⟩,
  ⟨0x3c3c16ccc, 0x700e0990621b91f0c0, 9181, 0x4256371cba908⟩,
  ⟨0x3c343cccc, 0x700e0990c23a91f0c0, 3898, 0x426358acb7910⟩,
  ⟨0x3c1c3c6cc, 0x700e08d0c23b90f0c0, 9273, 0x42537680a19cb⟩,
  ⟨0x343c96ccc, 0x700e0990629b91d0c0, 2816, 0x4263857901cba⟩,
  ⟨0x343c3cccc, 0x700e0990c23b91d0c0, 2815, 0x4263857910cba⟩,
  ⟨0x1696966ac, 0x700d08d0629ad4d840, 3994, 0x64215837cb90a⟩,
  ⟨0x1696966aa, 0x680d08d0629ad4d840, 5716, 0x146532870a9cb⟩,
  ⟨0x1696966a6, 0x580d08d0629ad4d840, 3964, 0x164258703bca9⟩,
  ⟨0x16969666a, 0x680b08d0629ad4d840, 3964, 0x164258703cba9⟩,
  ⟨0x169696666, 0x580b08d0629ad4d840, 9025, 0x2154678cba903⟩,
]

private theorem ok0361 : verifySharpSlice 4 9 0x102240ad 26 17 9 []
    moves0361 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0361 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102240ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102240ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0361

end IndependentCoreLight
