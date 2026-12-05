import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0489 : List LeafMove := [
]

private theorem ok0489 : verifySharpSlice 4 9 0x80008400d 26 20 9 []
    moves0489 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0489 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80008400d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80008400d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0489

private def moves0490 : List LeafMove := [
]

private theorem ok0490 : verifySharpSlice 4 9 0x40800108b 26 19 9 []
    moves0490 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0490 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40800108b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40800108b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0490

private def moves0491 : List LeafMove := [
]

private theorem ok0491 : verifySharpSlice 4 9 0x800010623 26 19 9 []
    moves0491 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0491 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800010623) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800010623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0491

private def moves0492 : List LeafMove := [
  ⟨0x3ccc3cc33, 0x10c118390c8338e70c0, 4908, 0x432865710cb9a⟩,
  ⟨0x16ac3ce95, 0x1141483d0c8338d5840, 2513, 0x2340658a719cb⟩,
  ⟨0x16aa5ae95, 0x1141483d0a8534d5840, 619, 0x31405286a7c9b⟩,
  ⟨0x16a696e95, 0x1141483d06892cd5840, 619, 0x21406385a7b9c⟩,
  ⟨0x166a5ae99, 0x1241483d0a8534b5840, 185, 0x314065827acb9⟩,
  ⟨0x166696e99, 0x1241483d06892cb5840, 1998, 0x214308657a9cb⟩,
]

private theorem ok0492 : verifySharpSlice 4 9 0x4040c20b 26 18 9 []
    moves0492 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0492 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4040c20b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4040c20b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0492

private def moves0493 : List LeafMove := [
]

private theorem ok0493 : verifySharpSlice 4 9 0x800100073 26 19 9 []
    moves0493 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0493 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800100073) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800100073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0493

private def moves0496 : List LeafMove := [
  ⟨0x3c33ccccd, 0x34460981c1c471f0c0, 8044, 0x32540761bac98⟩,
  ⟨0x3c33cccc7, 0x1c460981c1c471f0c0, 5616, 0x24357610cba98⟩,
]

private theorem ok0496 : verifySharpSlice 4 9 0x1020455 26 19 9 []
    moves0496 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0496 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020455) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0496

private def moves0497 : List LeafMove := [
]

private theorem ok0497 : verifySharpSlice 4 9 0x80002084d 26 19 9 []
    moves0497 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0497 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80002084d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80002084d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0497

private def moves0498 : List LeafMove := [
  ⟨0x3ccc33c33, 0x20c21838232338e70c0, 13200, 0x41053276cb98a⟩,
  ⟨0x16ac99e53, 0x20c2283c292938d5840, 5186, 0x5347612acb98⟩,
  ⟨0x16aa99e55, 0x2142283c292934d5840, 5150, 0x3542761acb98⟩,
  ⟨0x16a699e59, 0x2242283c29292cd5840, 5149, 0x3542671ac98b⟩,
  ⟨0x166a99e95, 0x2142483c292934b5840, 5149, 0x3542761ab98c⟩,
  ⟨0x166699e99, 0x2242483c29292cb5840, 5146, 0x35476a21cb98⟩,
]

private theorem ok0498 : verifySharpSlice 4 9 0x8080888b 26 18 9 []
    moves0498 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0498 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8080888b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8080888b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0498

end IndependentCoreLight
