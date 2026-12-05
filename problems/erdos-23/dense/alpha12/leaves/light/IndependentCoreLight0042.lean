import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0569 : List LeafMove := [
]

private theorem ok0569 : verifySharpSlice 4 9 0x850070b 26 17 9 []
    moves0569 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0569 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x850070b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x850070b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0569

private def moves0570 : List LeafMove := [
]

private theorem ok0570 : verifySharpSlice 4 9 0x4080006a3 26 18 9 []
    moves0570 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0570 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4080006a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4080006a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0570

private def moves0571 : List LeafMove := [
]

private theorem ok0571 : verifySharpSlice 4 9 0x18024a0b 26 17 9 []
    moves0571 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0571 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x18024a0b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x18024a0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0571

private def moves0574 : List LeafMove := [
  ⟨0x3c3c3cc3c, 0x70118984c83391f0c0, 4714, 0x463257108ba9c⟩,
  ⟨0x3c1c3ec3c, 0x70118984e83390f0c0, 8529, 0x325401769ac8b⟩,
  ⟨0x3c1c3e63c, 0x701188c4e83390f0c0, 5465, 0x125407639ca8b⟩,
  ⟨0x3c1c3ce3c, 0x701189c4c83390f0c0, 8529, 0x32540176a9c8b⟩,
  ⟨0x3c1c36e3c, 0x701189c4683390f0c0, 5465, 0x12540763ac98b⟩,
  ⟨0x349c366bc, 0x701588c4683394d0c0, 5649, 0x1264703b5c8a9⟩,
  ⟨0x343c3ccbc, 0x70158984c83391d0c0, 3790, 0x3264710b5c8a9⟩,
  ⟨0x169a5669e, 0x781488c4685354d840, 5303, 0x21650374cb8a9⟩,
  ⟨0x16969669e, 0x781488c46892d4d840, 7550, 0x6215037c4ba98⟩,
]

private theorem ok0574 : verifySharpSlice 4 9 0x1042120d 26 18 9 []
    moves0574 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0574 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1042120d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1042120d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0574

end IndependentCoreLight
