import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0455 : List LeafMove := [
]

private theorem ok0455 : verifySharpSlice 4 9 0x20810008b 26 19 9 []
    moves0455 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0455 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20810008b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20810008b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0455

private def moves0456 : List LeafMove := [
  ⟨0x3cc3ccc33, 0x10c118381c8c46e70c0, 6824, 0x43257610bc8a9⟩,
  ⟨0x16a96ec95, 0x114148381e8652d5840, 5230, 0x234507169b8ca⟩,
  ⟨0x16a96ea95, 0x114148341e8652d5840, 1492, 0x3154026798cab⟩,
  ⟨0x16a96e695, 0x1141482c1e8652d5840, 5269, 0x214507369b8ca⟩,
  ⟨0x16a96ce95, 0x1141483c1c8652d5840, 5230, 0x23450716ab8c9⟩,
  ⟨0x16a96ae95, 0x1141483c1a8652d5840, 1492, 0x31540267a8c9b⟩,
  ⟨0x16a966e95, 0x1141483c168652d5840, 5269, 0x21450736ab8c9⟩,
  ⟨0x16696ea99, 0x124148341e8652b5840, 455, 0x3145026798cba⟩,
  ⟨0x16696e699, 0x1241482c1e8652b5840, 8528, 0x2154036798acb⟩,
  ⟨0x16696ae99, 0x1241483c1a8652b5840, 455, 0x31450267a8cb9⟩,
  ⟨0x166966e99, 0x1241483c168652b5840, 8528, 0x21540367a89cb⟩,
]

private theorem ok0456 : verifySharpSlice 4 9 0x40408613 26 18 9 []
    moves0456 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0456 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40408613) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40408613 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0456

private def moves0457 : List LeafMove := [
]

private theorem ok0457 : verifySharpSlice 4 9 0x800040465 26 19 9 []
    moves0457 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0457 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800040465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800040465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0457

private def moves0459 : List LeafMove := [
  ⟨0x3cc3ccc33, 0x8c818381c8c86e70c0, 3177, 0x432871056cba9⟩,
  ⟨0x16a5aec59, 0xa4828381e8a8ad5840, 2495, 0x3240581967abc⟩,
  ⟨0x16a5aea59, 0xa4828341e8a8ad5840, 1270, 0x3410528796bac⟩,
  ⟨0x16a5ae659, 0xa48282c1e8a8ad5840, 1257, 0x2410835697cab⟩,
  ⟨0x16a5ace59, 0xa48283c1c8a8ad5840, 2495, 0x3240581a679bc⟩,
  ⟨0x16a5aae59, 0xa48283c1a8a8ad5840, 1270, 0x34105287a6b9c⟩,
  ⟨0x16a5a6e59, 0xa48283c168a8ad5840, 1257, 0x24108356a7c9b⟩,
  ⟨0x16696ea99, 0xa4848341e8692b5840, 189, 0x3140582679bca⟩,
  ⟨0x16696e699, 0xa48482c1e8692b5840, 2752, 0x2140358796bca⟩,
  ⟨0x16696ae99, 0xa48483c1a8692b5840, 189, 0x314058267abc9⟩,
  ⟨0x166966e99, 0xa48483c168692b5840, 2752, 0x21403587a6bc9⟩,
]

private theorem ok0459 : verifySharpSlice 4 9 0x22008623 26 18 9 []
    moves0459 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0459 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x22008623) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x22008623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0459

private def moves0461 : List LeafMove := [
]

private theorem ok0461 : verifySharpSlice 4 9 0x1002a3 26 20 9 []
    moves0461 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0461 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1002a3) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0461

private def moves0462 : List LeafMove := [
]

private theorem ok0462 : verifySharpSlice 4 9 0x1520b 26 19 9 []
    moves0462 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0462 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1520b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1520b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0462

private def moves0463 : List LeafMove := [
]

private theorem ok0463 : verifySharpSlice 4 9 0x80006a3 26 19 9 []
    moves0463 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0463 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80006a3) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80006a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0463

private def moves0464 : List LeafMove := [
]

private theorem ok0464 : verifySharpSlice 4 9 0x40d20b 26 18 9 []
    moves0464 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0464 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40d20b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40d20b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0464

private def moves0465 : List LeafMove := [
]

private theorem ok0465 : verifySharpSlice 4 9 0x8000086a3 26 18 9 []
    moves0465 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0465 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8000086a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8000086a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0465

end IndependentCoreLight
