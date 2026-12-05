import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0237 : List LeafMove := [
  ⟨0x3c3ccccc3, 0x20c0e0381c4c991f0c0, 4114, 0x432657ba9c810⟩,
]

private theorem ok0237 : verifySharpSlice 4 9 0x80208525 26 18 9 []
    moves0237 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0237 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80208525) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80208525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0237

private def moves0240 : List LeafMove := [
]

private theorem ok0240 : verifySharpSlice 4 9 0x2020856d 26 16 9 []
    moves0240 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0240 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020856d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0240

private def moves0241 : List LeafMove := [
]

private theorem ok0241 : verifySharpSlice 4 9 0x2a63 26 19 9 []
    moves0241 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0241 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2a63) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2a63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0241

private def moves0242 : List LeafMove := [
]

private theorem ok0242 : verifySharpSlice 4 9 0x406a3 26 19 9 []
    moves0242 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0242 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x406a3) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x406a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0242

private def moves0243 : List LeafMove := [
]

private theorem ok0243 : verifySharpSlice 4 9 0xc52d 26 18 9 []
    moves0243 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0243 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xc52d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xc52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0243

private def moves0244 : List LeafMove := [
  ⟨0x3c3ccc33d, 0x34419061c1c991f0c0, 4001, 0x47320615bac98⟩,
  ⟨0x3c3ccc337, 0x1c419061c1c991f0c0, 4001, 0x7410253698cba⟩,
]

private theorem ok0244 : verifySharpSlice 4 9 0x1040465 26 19 9 []
    moves0244 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0244 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1040465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1040465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0244

private def moves0245 : List LeafMove := [
]

private theorem ok0245 : verifySharpSlice 4 9 0x209265 26 18 9 []
    moves0245 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0245 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x209265) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x209265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0245

private def moves0246 : List LeafMove := [
]

private theorem ok0246 : verifySharpSlice 4 9 0x20c52d 26 17 9 []
    moves0246 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0246 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20c52d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0246

private def moves0247 : List LeafMove := [
  ⟨0x3c3c33ccc, 0x700e0388383991f0c0, 2978, 0x4327651098cba⟩,
  ⟨0x169699ea6, 0x580d03c89898d4d840, 459, 0x3741025a6cb98⟩,
  ⟨0x169699e6a, 0x680b03c89898d4d840, 459, 0x3741025a6bc98⟩,
  ⟨0x169699e66, 0x580b03c89898d4d840, 2482, 0x4721306a598cb⟩,
  ⟨0x169699ae6, 0x580f03489898d4d840, 459, 0x3741025b6ca98⟩,
  ⟨0x169699a6e, 0x780b03489898d4d840, 459, 0x3741025c6ba98⟩,
  ⟨0x1696996ea, 0x680f02c89898d4d840, 459, 0x3741025b6ac98⟩,
  ⟨0x1696996e6, 0x580f02c89898d4d840, 2482, 0x4721306b598ca⟩,
  ⟨0x1696996ae, 0x780d02c89898d4d840, 459, 0x3741025c6ab98⟩,
  ⟨0x16969966e, 0x780b02c89898d4d840, 2482, 0x4721306c598ba⟩,
]

private theorem ok0247 : verifySharpSlice 4 9 0x1020a225 26 18 9 []
    moves0247 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0247 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020a225) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020a225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0247

private def moves0248 : List LeafMove := [
]

private theorem ok0248 : verifySharpSlice 4 9 0x10209265 26 17 9 []
    moves0248 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0248 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10209265) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10209265 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0248

private def moves0249 : List LeafMove := [
  ⟨0x3c33ccc3, 0x4c0e0391c43a764c00, 1177, 0x4632108759bac⟩,
  ⟨0x3c33cc5a, 0x680a8391c43a764c00, 1176, 0x4632108759acb⟩,
  ⟨0x3c33cc3c, 0x70098391c43a764c00, 1177, 0x4632108759cab⟩,
  ⟨0x3c33c5ca, 0x680e02b1c43a764c00, 1176, 0x4632108759bca⟩,
  ⟨0x3c33c5ac, 0x700d02b1c43a764c00, 1176, 0x4632108759cba⟩,
  ⟨0x3c33c3cc, 0x700e0271c43a764c00, 1177, 0x4632108759cba⟩,
]

private theorem ok0249 : verifySharpSlice 4 9 0x1020c52d 26 16 9 []
    moves0249 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0249 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020c52d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020c52d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0249

end IndependentCoreLight
