import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0203 : List LeafMove := [
  ⟨0x3cc3ccc3c, 0x30118381c1cc6e70c0, 6751, 0x432576ba9810c⟩,
  ⟨0x3cc3ccc35, 0x14118381c1cc6e70c0, 6812, 0x4235706b1a98c⟩,
  ⟨0x3cc3ccc33, 0xc118381c1cc6e70c0, 6866, 0x43257610ba98c⟩,
]

private theorem ok0203 : verifySharpSlice 4 9 0x408473 26 18 9 []
    moves0203 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0203 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408473) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0203

private def moves0204 : List LeafMove := [
]

private theorem ok0204 : verifySharpSlice 4 9 0x20810004b 26 19 9 []
    moves0204 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0204 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20810004b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20810004b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0204

private def moves0205 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x8c0e0381c1c991f0c0, 6191, 0x43256c710ba98⟩,
]

private theorem ok0205 : verifySharpSlice 4 9 0x20208465 26 18 9 []
    moves0205 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0205 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20208465) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20208465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0205

private def moves0206 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x20c0e0381c1c991f0c0, 2593, 0x432675cba9810⟩,
]

private theorem ok0206 : verifySharpSlice 4 9 0x80208465 26 18 9 []
    moves0206 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0206 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80208465) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80208465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0206

private def moves0208 : List LeafMove := [
]

private theorem ok0208 : verifySharpSlice 4 9 0x6a3 26 20 9 []
    moves0208 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0208 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x6a3) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x6a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0208

private def moves0209 : List LeafMove := [
]

private theorem ok0209 : verifySharpSlice 4 9 0x86a3 26 19 9 []
    moves0209 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0209 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x86a3) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x86a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0209

private def moves0210 : List LeafMove := [
]

private theorem ok0210 : verifySharpSlice 4 9 0x2086a3 26 18 9 []
    moves0210 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0210 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2086a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2086a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0210

private def moves0211 : List LeafMove := [
]

private theorem ok0211 : verifySharpSlice 4 9 0x102086a3 26 17 9 []
    moves0211 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0211 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102086a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102086a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0211

private def moves0212 : List LeafMove := [
]

private theorem ok0212 : verifySharpSlice 4 9 0xb0b 26 20 9 []
    moves0212 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0212 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xb0b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xb0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0212

private def moves0213 : List LeafMove := [
]

private theorem ok0213 : verifySharpSlice 4 9 0x10623 26 20 9 []
    moves0213 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0213 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10623) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0213

private def moves0214 : List LeafMove := [
]

private theorem ok0214 : verifySharpSlice 4 9 0x100073 26 20 9 []
    moves0214 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0214 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100073) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0214

private def moves0215 : List LeafMove := [
  ⟨0x3ccc3c3dc, 0x30068461cc338e70c0, 4820, 0x43285760ba91c⟩,
  ⟨0x3ccc3c3d6, 0x18068461cc338e70c0, 4979, 0x423801765a9bc⟩,
  ⟨0x3ccc3c3d5, 0x14068461cc338e70c0, 6854, 0x42308576ba91c⟩,
  ⟨0x3ccc3c3d3, 0xc068461cc338e70c0, 6885, 0x432085761ba9c⟩,
  ⟨0x3ccc3c3cd, 0x34060461cc338e70c0, 4820, 0x43285760ca91b⟩,
  ⟨0x3ccc3c3c7, 0x1c060461cc338e70c0, 7472, 0x423108765ca9b⟩,
  ⟨0x3ccc3c37c, 0x30038461cc338e70c0, 7472, 0x423108765ba9c⟩,
  ⟨0x3ccc3c379, 0x24038461cc338e70c0, 6884, 0x432085761ba9c⟩,
  ⟨0x3ccc3c375, 0x14038461cc338e70c0, 3022, 0x2403176589abc⟩,
  ⟨0x3ccc3c373, 0xc038461cc338e70c0, 10331, 0x421083765ab9c⟩,
  ⟨0x3ccc3c35e, 0x38028461cc338e70c0, 4979, 0x423810765a9cb⟩,
  ⟨0x3ccc3c35d, 0x34028461cc338e70c0, 6854, 0x42308576ca91b⟩,
  ⟨0x3ccc3c35b, 0x2c028461cc338e70c0, 6884, 0x423085761ca9b⟩,
  ⟨0x3ccc3c357, 0x1c028461cc338e70c0, 3022, 0x2403176589acb⟩,
  ⟨0x3ccc3c33d, 0x34018461cc338e70c0, 6885, 0x432085761ca9b⟩,
  ⟨0x3ccc3c337, 0x1c018461cc338e70c0, 10331, 0x421083765ac9b⟩,
]

private theorem ok0215 : verifySharpSlice 4 9 0x1070b 26 19 9 []
    moves0215 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0215 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1070b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1070b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0215

private def moves0216 : List LeafMove := [
]

private theorem ok0216 : verifySharpSlice 4 9 0x410008b 26 20 9 []
    moves0216 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0216 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x410008b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x410008b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0216

private def moves0217 : List LeafMove := [
]

private theorem ok0217 : verifySharpSlice 4 9 0x8000465 26 20 9 []
    moves0217 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0217 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8000465) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8000465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0217

private def moves0218 : List LeafMove := [
  ⟨0x3cc3ccc3d, 0x34118381c8c86e70c0, 4605, 0x4327605bc81a9⟩,
  ⟨0x3cc3ccc37, 0x1c118381c8c86e70c0, 7425, 0x42310765cba98⟩,
]

private theorem ok0218 : verifySharpSlice 4 9 0x408623 26 19 9 []
    moves0218 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0218 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408623) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0218

private def moves0219 : List LeafMove := [
  ⟨0x3cc3ccc3d, 0x36018181c1cc6e70c0, 4628, 0x4327650cb1a98⟩,
  ⟨0x3cc3ccc37, 0x1e018181c1cc6e70c0, 7426, 0x42310765cb98a⟩,
  ⟨0x3cc3cc5ae, 0x3a0500a1c1cc6e70c0, 4627, 0x4327165cb0a98⟩,
  ⟨0x3cc3cc5ad, 0x360500a1c1cc6e70c0, 4627, 0x4237065ca1b98⟩,
  ⟨0x3cc3cc5ab, 0x2e0500a1c1cc6e70c0, 2260, 0x34210765cb98a⟩,
  ⟨0x3cc3cc5a7, 0x1e0500a1c1cc6e70c0, 2260, 0x24301765ca98b⟩,
  ⟨0x3cc3cc3cd, 0x36060061c1cc6e70c0, 4628, 0x4327650ca1b98⟩,
  ⟨0x3cc3cc3c7, 0x1e060061c1cc6e70c0, 7426, 0x42310765ca98b⟩,
]

private theorem ok0219 : verifySharpSlice 4 9 0x8000473 26 19 9 []
    moves0219 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0219 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8000473) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8000473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0219

end IndependentCoreLight
