import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0162 : List LeafMove := [
]

private theorem ok0162 : verifySharpSlice 4 9 0x10208455 26 18 9 []
    moves0162 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0162 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208455) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0162

private def moves0163 : List LeafMove := [
]

private theorem ok0163 : verifySharpSlice 4 9 0x16d 26 20 9 []
    moves0163 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0163 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x16d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x16d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0163

private def moves0164 : List LeafMove := [
]

private theorem ok0164 : verifySharpSlice 4 9 0x106d 26 20 9 []
    moves0164 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0164 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x106d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0164

private def moves0166 : List LeafMove := [
]

private theorem ok0166 : verifySharpSlice 4 9 0x2104d 26 20 9 []
    moves0166 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0166 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2104d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2104d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0166

private def moves0167 : List LeafMove := [
  ⟨0x3c3cccc73, 0xc038381c4cb91f0c0, 4804, 0x42637510b8a9c⟩,
  ⟨0x3c3cccc37, 0x1c018381c4cb91f0c0, 4804, 0x42637510c8a9b⟩,
]

private theorem ok0167 : verifySharpSlice 4 9 0x852d 26 19 9 []
    moves0167 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0167 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x852d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0167

private def moves0168 : List LeafMove := [
  ⟨0x3c3ccccc3, 0xc060381c5cb91f0c0, 5134, 0x432687510a9cb⟩,
  ⟨0x3c3cccc5a, 0x28028381c5cb91f0c0, 5135, 0x432687510a9cb⟩,
  ⟨0x3c3cccc59, 0x24028381c5cb91f0c0, 5121, 0x43260875a9cb1⟩,
  ⟨0x3c3cccc56, 0x18028381c5cb91f0c0, 4671, 0x246387510a9cb⟩,
  ⟨0x3c3cccc53, 0xc028381c5cb91f0c0, 5133, 0x423608751a9cb⟩,
  ⟨0x3c3cccc3c, 0x30018381c5cb91f0c0, 5134, 0x432687510a9bc⟩,
  ⟨0x3c3cccc35, 0x14018381c5cb91f0c0, 5133, 0x423608751a9bc⟩,
  ⟨0x3c3cccc33, 0xc018381c5cb91f0c0, 5132, 0x432610875a9cb⟩,
]

private theorem ok0168 : verifySharpSlice 4 9 0x856d 26 18 9 []
    moves0168 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0168 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x856d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0168

private def moves0169 : List LeafMove := [
]

private theorem ok0169 : verifySharpSlice 4 9 0x208400b 26 20 9 []
    moves0169 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0169 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208400b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208400b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0169

private def moves0170 : List LeafMove := [
]

private theorem ok0170 : verifySharpSlice 4 9 0x208525 26 19 9 []
    moves0170 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0170 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208525) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0170

private def moves0171 : List LeafMove := [
  ⟨0x3c3ccccc3, 0xc0e0381c4cb91f0c0, 4562, 0x4326758ba910c⟩,
]

private theorem ok0171 : verifySharpSlice 4 9 0x20852d 26 18 9 []
    moves0171 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0171 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20852d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0171

private def moves0172 : List LeafMove := [
  ⟨0x16966acc9, 0x240e0381a56ad4d840, 3686, 0x426318750ba9c⟩,
  ⟨0x16966acc3, 0xc0e0381a56ad4d840, 3683, 0x4216387509bac⟩,
  ⟨0x16966aca9, 0x240d0381a56ad4d840, 3686, 0x416328750b9ac⟩,
  ⟨0x16966aca5, 0x140d0381a56ad4d840, 3683, 0x412638750ab9c⟩,
  ⟨0x16966ac69, 0x240b0381a56ad4d840, 3692, 0x42163875b0a9c⟩,
  ⟨0x16966aac9, 0x240e0341a56ad4d840, 3686, 0x416328750a9bc⟩,
  ⟨0x16966aac5, 0x140e0341a56ad4d840, 3683, 0x412638750ba9c⟩,
  ⟨0x16966a6c9, 0x240e02c1a56ad4d840, 3692, 0x42163875a0b9c⟩,
  ⟨0x169666ac9, 0x240e0341656ad4d840, 3692, 0x4216387590bac⟩,
]

private theorem ok0172 : verifySharpSlice 4 9 0x20856d 26 17 9 []
    moves0172 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0172 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20856d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0172

private def moves0173 : List LeafMove := [
]

private theorem ok0173 : verifySharpSlice 4 9 0x20410004b 26 19 9 []
    moves0173 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0173 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20410004b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20410004b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0173

private def moves0174 : List LeafMove := [
]

private theorem ok0174 : verifySharpSlice 4 9 0x10208525 26 18 9 []
    moves0174 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0174 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208525) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0174

private def moves0175 : List LeafMove := [
]

private theorem ok0175 : verifySharpSlice 4 9 0x1020852d 26 17 9 []
    moves0175 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0175 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020852d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0175

private def moves0176 : List LeafMove := [
]

private theorem ok0176 : verifySharpSlice 4 9 0x1020856d 26 16 9 []
    moves0176 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0176 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020856d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0176

private def moves0177 : List LeafMove := [
  ⟨0x3cccc333d, 0x3411846231c38e70c0, 12139, 0x540321876cba9⟩,
  ⟨0x3cccc3337, 0x1c11846231c38e70c0, 12139, 0x452103ba9c876⟩,
]

private theorem ok0177 : verifySharpSlice 4 9 0x41084b 26 19 9 []
    moves0177 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0177 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x41084b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x41084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0177

end IndependentCoreLight
