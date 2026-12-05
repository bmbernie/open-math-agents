import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0256 : List LeafMove := [
  ⟨0x3c3cccc3d, 0x36018184c1cb91f0c0, 2954, 0x3264075cb1a98⟩,
  ⟨0x3c3cccc37, 0x1e018184c1cb91f0c0, 1427, 0x26431075bc98a⟩,
  ⟨0x3c3ccc5ae, 0x3a0500a4c1cb91f0c0, 3137, 0x3264175cba098⟩,
  ⟨0x3c3ccc5ad, 0x360500a4c1cb91f0c0, 3137, 0x2364075cab198⟩,
  ⟨0x3c3ccc5ab, 0x2e0500a4c1cb91f0c0, 1428, 0x36421075a98cb⟩,
  ⟨0x3c3ccc5a7, 0x1e0500a4c1cb91f0c0, 1428, 0x26430175b98ca⟩,
  ⟨0x3c3ccc3cd, 0x36060064c1cb91f0c0, 2954, 0x3264075ca1b98⟩,
  ⟨0x3c3ccc3c7, 0x1e060064c1cb91f0c0, 1427, 0x26431075ac98b⟩,
]

private theorem ok0256 : verifySharpSlice 4 9 0x800106d 26 19 9 []
    moves0256 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0256 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800106d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0256

private def moves0257 : List LeafMove := [
  ⟨0x3cc3ccc3c, 0x30118388c9c86e70c0, 4834, 0x4327586ab910c⟩,
  ⟨0x3cc3ccc35, 0x14118388c9c86e70c0, 4817, 0x427358609b1ac⟩,
  ⟨0x3cc3ccc33, 0xc118388c9c86e70c0, 4949, 0x473258610b9ac⟩,
  ⟨0x16a5aac97, 0x1c148388a9a8ad5840, 390, 0x317402586ca9b⟩,
  ⟨0x16a5aa69d, 0x341482c8a9a8ad5840, 381, 0x317402586acb9⟩,
  ⟨0x166966a9d, 0x3414834869692b5840, 1756, 0x2147305869bca⟩,
]

private theorem ok0257 : verifySharpSlice 4 9 0x40a263 26 18 9 []
    moves0257 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0257 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40a263) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40a263 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0257

private def moves0260 : List LeafMove := [
]

private theorem ok0260 : verifySharpSlice 4 9 0x20208400b 26 19 9 []
    moves0260 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0260 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208400b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208400b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0260

private def moves0261 : List LeafMove := [
]

private theorem ok0261 : verifySharpSlice 4 9 0x80002104d 26 19 9 []
    moves0261 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0261 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80002104d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80002104d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0261

private def moves0262 : List LeafMove := [
  ⟨0x3cc3cccc3, 0x8c0e0388c8c86e70c0, 4869, 0x324756bac9810⟩,
]

private theorem ok0262 : verifySharpSlice 4 9 0x2020a223 26 18 9 []
    moves0262 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0262 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020a223) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020a223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0262

private def moves0267 : List LeafMove := [
  ⟨0x3c3ccc33c, 0x130118461c1c391f0c0, 11718, 0x4532610bac987⟩,
]

private theorem ok0267 : verifySharpSlice 4 9 0x4041044d 26 18 9 []
    moves0267 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0267 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4041044d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4041044d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0267

private def moves0270 : List LeafMove := [
]

private theorem ok0270 : verifySharpSlice 4 9 0x40956d 26 16 9 []
    moves0270 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0270 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40956d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0270

private def moves0272 : List LeafMove := [
]

private theorem ok0272 : verifySharpSlice 4 9 0x2020916d 26 16 9 []
    moves0272 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0272 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020916d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0272

private def moves0274 : List LeafMove := [
]

private theorem ok0274 : verifySharpSlice 4 9 0x52663 26 17 9 []
    moves0274 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0274 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x52663) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x52663 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0274

private def moves0275 : List LeafMove := [
]

private theorem ok0275 : verifySharpSlice 4 9 0x100aa63 26 17 9 []
    moves0275 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0275 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100aa63) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100aa63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0275

end IndependentCoreLight
