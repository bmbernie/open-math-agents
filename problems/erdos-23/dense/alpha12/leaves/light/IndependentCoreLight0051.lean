import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0708 : List LeafMove := [
  ⟨0x3cc3cc3c1, 0x4040e4468c8c86e70c0, 1411, 0x4732a96580b1c⟩,
  ⟨0x3cc3cc343, 0x40c0a4468c8c86e70c0, 2020, 0x742a3569108cb⟩,
  ⟨0x3cc3cc1c3, 0x40c0e4428c8c86e70c0, 3818, 0x473208956c1ab⟩,
  ⟨0x3cc3c43c3, 0x40c0e446848c86e70c0, 648, 0x247a103865c9b⟩,
  ⟨0x3cc34c3c9, 0x4240e4468c8486e70c0, 1524, 0x32740a6958c1b⟩,
  ⟨0x3cc34c3c3, 0x40c0e4468c8486e70c0, 657, 0x274310a659c8b⟩,
  ⟨0x3cc1cc3c3, 0x40c0e4468c8c82e70c0, 2350, 0x432a807965c1b⟩,
  ⟨0x3cc16c3c9, 0x4240e4468c8682e70c0, 1585, 0x3428a05697bc1⟩,
  ⟨0x3c43cc3c3, 0x40c0e4468c8c86a70c0, 1236, 0x2473108a59c6b⟩,
  ⟨0x34c3cc3c3, 0x40c0e4468c8c86e50c0, 588, 0x2473a10869cb5⟩,
  ⟨0x1669669a9, 0x4240d452868692b5840, 2421, 0x173408a2956cb⟩,
  ⟨0x166966969, 0x4240b452868692b5840, 4420, 0x721a804569c3b⟩,
]

private theorem ok0708 : verifySharpSlice 4 9 0x100312223 26 17 9 []
    moves0708 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0708 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100312223) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100312223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0708

private def moves0710 : List LeafMove := [
  ⟨0x3cc3cc3c1, 0x806060468c9c86e70c0, 2780, 0x7432a86590b1c⟩,
  ⟨0x3cc3cc343, 0x80e020468c9c86e70c0, 2040, 0x742a3586109cb⟩,
  ⟨0x3cc3cc1c3, 0x80e060428c9c86e70c0, 3195, 0x3247095861bac⟩,
  ⟨0x3cc3cc163, 0x80e030428c9c86e70c0, 2781, 0x2741059386abc⟩,
  ⟨0x3cc3c43c9, 0x82606046849c86e70c0, 2884, 0x7234a0865c9b1⟩,
  ⟨0x3cc3c43c3, 0x80e06046849c86e70c0, 592, 0x2743a10586c9b⟩,
  ⟨0x3cc34c3c3, 0x80e060468c9486e70c0, 646, 0x247a103965cb8⟩,
  ⟨0x3cc1cc3c3, 0x80e060468c9c82e70c0, 3019, 0x432a908675c1b⟩,
  ⟨0x3cc1c63c9, 0x82606046869c82e70c0, 613, 0x324a9075861cb⟩,
  ⟨0x3c43cc3c3, 0x80e060468c9c86a70c0, 646, 0x247a103985cb6⟩,
  ⟨0x34c3cc963, 0x80e030528c9c86e50c0, 1263, 0x2471a09386c5b⟩,
  ⟨0x34c3cc3c3, 0x80e060468c9c86e50c0, 653, 0x247a103986c5b⟩,
  ⟨0x16a5aa965, 0x816030528a9a8ad5840, 2423, 0x172a0943865cb⟩,
  ⟨0x166966969, 0x82603052869692b5840, 4738, 0x721a908645c3b⟩,
]

private theorem ok0710 : verifySharpSlice 4 9 0x208012263 26 17 9 []
    moves0710 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0710 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208012263) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208012263 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0710

private def moves0715 : List LeafMove := [
]

private theorem ok0715 : verifySharpSlice 4 9 0x4200ca0d 26 17 9 []
    moves0715 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0715 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4200ca0d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4200ca0d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0715

private def moves0716 : List LeafMove := [
]

private theorem ok0716 : verifySharpSlice 4 9 0x80000aaa3 26 17 9 []
    moves0716 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0716 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80000aaa3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80000aaa3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0716

end IndependentCoreLight
