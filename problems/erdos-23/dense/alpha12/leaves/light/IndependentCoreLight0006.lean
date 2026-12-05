import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0098 : List LeafMove := [
  ⟨0x7e071d8e38, 0x4e03c4b08787f038000, 11648, 0x6798cb43a5210⟩,
  ⟨0x7e031f8e1c, 0x4703c4f08783f038000, 12055, 0x679a8cb435102⟩,
  ⟨0x76231f8e1c, 0x4703c4f087a3b038000, 7073, 0x6987ac43b5102⟩,
  ⟨0x76071f8e38, 0x4e03c4f08787b038000, 7072, 0x6987a43cb5210⟩,
  ⟨0x37238dcb1c, 0x470364b8a3a3b818000, 10720, 0x7a896bc321054⟩,
  ⟨0x37238dc71c, 0x4702e4b8a3a3b818000, 10735, 0x7a896bc432105⟩,
]

private theorem ok0098 : verifySharpSlice 6 7 0x20655 27 20 7 []
    moves0098 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0098 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x20655) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x20655 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0098

private def moves0099 : List LeafMove := [
]

private theorem ok0099 : verifySharpSlice 6 7 0x1002a3 27 21 7 []
    moves0099 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0099 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1002a3) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0099

private def moves0100 : List LeafMove := [
]

private theorem ok0100 : verifySharpSlice 6 7 0x1520b 27 20 7 []
    moves0100 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0100 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1520b) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1520b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0100

private def moves0101 : List LeafMove := [
]

private theorem ok0101 : verifySharpSlice 6 7 0x114223 27 20 7 []
    moves0101 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0101 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x114223) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x114223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0101

private def moves0102 : List LeafMove := [
]

private theorem ok0102 : verifySharpSlice 6 7 0x844b 28 22 7 []
    moves0102 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0102 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x844b) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0102

private def moves0103 : List LeafMove := [
]

private theorem ok0103 : verifySharpSlice 6 7 0x1044b 28 22 7 []
    moves0103 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0103 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x1044b) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x1044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0103

private def moves0104 : List LeafMove := [
]

private theorem ok0104 : verifySharpSlice 6 7 0x473 28 22 7 []
    moves0104 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0104 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x473) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0104

private def moves0105 : List LeafMove := [
]

private theorem ok0105 : verifySharpSlice 6 7 0x8465 28 22 7 []
    moves0105 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0105 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8465) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0105

private def moves0106 : List LeafMove := [
]

private theorem ok0106 : verifySharpSlice 6 7 0x8473 28 21 7 []
    moves0106 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0106 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8473) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0106

private def moves0107 : List LeafMove := [
]

private theorem ok0107 : verifySharpSlice 6 7 0x8455 28 22 7 []
    moves0107 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0107 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8455) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0107

private def moves0108 : List LeafMove := [
]

private theorem ok0108 : verifySharpSlice 6 7 0x16d 28 22 7 []
    moves0108 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0108 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x16d) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x16d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0108

private def moves0109 : List LeafMove := [
]

private theorem ok0109 : verifySharpSlice 6 7 0x106d 28 22 7 []
    moves0109 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0109 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x106d) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x106d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0109

private def moves0110 : List LeafMove := [
  ⟨0x7e07e38e07, 0x1c3c2f17887f038000, 10604, 0x68a97543bc210⟩,
]

private theorem ok0110 : verifySharpSlice 6 7 0x56d 28 21 7 []
    moves0110 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0110 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x56d) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x56d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0110

private def moves0111 : List LeafMove := [
]

private theorem ok0111 : verifySharpSlice 6 7 0x2104d 28 22 7 []
    moves0111 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0111 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2104d) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2104d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0111

private def moves0112 : List LeafMove := [
]

private theorem ok0112 : verifySharpSlice 6 7 0x852d 28 21 7 []
    moves0112 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0112 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x852d) 28 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0112

private def moves0113 : List LeafMove := [
]

private theorem ok0113 : verifySharpSlice 6 7 0x2084b 28 22 7 []
    moves0113 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0113 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x2084b) 28 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x2084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0113

end IndependentCoreLight
