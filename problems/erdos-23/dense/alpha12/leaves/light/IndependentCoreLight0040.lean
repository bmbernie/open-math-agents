import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0538 : List LeafMove := [
  ⟨0x3cc3c3cc1, 0x840e039438c46e70c0, 6187, 0x432578960ba1c⟩,
  ⟨0x3cc3c3c43, 0x8c0a039438c46e70c0, 8293, 0x4259738106cab⟩,
  ⟨0x3cc3c34c3, 0x8c0e029438c46e70c0, 8293, 0x4259738106cba⟩,
  ⟨0x3cc3c1cc3, 0x8c0e039418c46e70c0, 6411, 0x43258706c91ba⟩,
  ⟨0x3cc343cc3, 0x8c0e039438446e70c0, 8749, 0x425793106c8ba⟩,
  ⟨0x3cc1c3cc3, 0x8c0e039438c42e70c0, 6408, 0x43258906c71ba⟩,
  ⟨0x3c43c3cc3, 0x8c0e039438c46a70c0, 8228, 0x425937810cba6⟩,
  ⟨0x34c3c3cc9, 0xa40e039438c46e50c0, 1630, 0x423798605c1ba⟩,
  ⟨0x34c3c3cc3, 0x8c0e039438c46e50c0, 1959, 0x4287396105cba⟩,
  ⟨0x166969ac9, 0xa40e035498652b5840, 300, 0x3452108697bac⟩,
  ⟨0x166969aa9, 0xa40d035498652b5840, 473, 0x3145086972bac⟩,
  ⟨0x166969a69, 0xa40b035498652b5840, 8630, 0x1453028697bac⟩,
  ⟨0x1669696a9, 0xa40d02d498652b5840, 8630, 0x1453028697abc⟩,
  ⟨0x166969669, 0xa40b02d498652b5840, 5736, 0x214597068c3ba⟩,
]

private theorem ok0538 : verifySharpSlice 4 9 0x2020d213 26 17 9 []
    moves0538 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0538 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020d213) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020d213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0538

private def moves0541 : List LeafMove := [
]

private theorem ok0541 : verifySharpSlice 4 9 0x114223 26 19 9 []
    moves0541 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0541 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x114223) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x114223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0541

private def moves0542 : List LeafMove := [
]

private theorem ok0542 : verifySharpSlice 4 9 0x10c0ad 26 18 9 []
    moves0542 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0542 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10c0ad) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10c0ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0542

private def moves0543 : List LeafMove := [
]

private theorem ok0543 : verifySharpSlice 4 9 0x314223 26 18 9 []
    moves0543 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0543 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x314223) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x314223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0543

private def moves0544 : List LeafMove := [
]

private theorem ok0544 : verifySharpSlice 4 9 0x314073 26 17 9 []
    moves0544 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0544 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x314073) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x314073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0544

private def moves0545 : List LeafMove := [
]

private theorem ok0545 : verifySharpSlice 4 9 0x10300aa3 26 17 9 []
    moves0545 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0545 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10300aa3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10300aa3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0545

private def moves0546 : List LeafMove := [
]

private theorem ok0546 : verifySharpSlice 4 9 0x10314223 26 17 9 []
    moves0546 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0546 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10314223) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10314223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0546

end IndependentCoreLight
