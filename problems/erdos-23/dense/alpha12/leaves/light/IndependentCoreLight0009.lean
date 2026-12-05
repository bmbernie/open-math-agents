import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0146 : List LeafMove := [
]

private theorem ok0146 : verifySharpSlice 4 9 0x1044b 26 20 9 []
    moves0146 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0146 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1044b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0146

private def moves0147 : List LeafMove := [
]

private theorem ok0147 : verifySharpSlice 4 9 0x800044b 26 20 9 []
    moves0147 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0147 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800044b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0147

private def moves0148 : List LeafMove := [
]

private theorem ok0148 : verifySharpSlice 4 9 0x40844b 26 19 9 []
    moves0148 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0148 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40844b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0148

private def moves0149 : List LeafMove := [
]

private theorem ok0149 : verifySharpSlice 4 9 0x80000844b 26 19 9 []
    moves0149 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0149 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80000844b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80000844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0149

private def moves0150 : List LeafMove := [
]

private theorem ok0150 : verifySharpSlice 4 9 0x2020844b 26 18 9 []
    moves0150 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0150 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020844b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0150

private def moves0151 : List LeafMove := [
]

private theorem ok0151 : verifySharpSlice 4 9 0x473 26 20 9 []
    moves0151 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0151 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x473) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0151

private def moves0152 : List LeafMove := [
]

private theorem ok0152 : verifySharpSlice 4 9 0x8465 26 20 9 []
    moves0152 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0152 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8465) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0152

private def moves0153 : List LeafMove := [
]

private theorem ok0153 : verifySharpSlice 4 9 0x8473 26 19 9 []
    moves0153 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0153 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8473) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0153

private def moves0154 : List LeafMove := [
]

private theorem ok0154 : verifySharpSlice 4 9 0x410004b 26 20 9 []
    moves0154 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0154 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x410004b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x410004b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0154

private def moves0155 : List LeafMove := [
]

private theorem ok0155 : verifySharpSlice 4 9 0x208465 26 19 9 []
    moves0155 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0155 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0155

private def moves0156 : List LeafMove := [
]

private theorem ok0156 : verifySharpSlice 4 9 0x208473 26 18 9 []
    moves0156 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0156 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208473) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0156

private def moves0157 : List LeafMove := [
]

private theorem ok0157 : verifySharpSlice 4 9 0x40800044b 26 19 9 []
    moves0157 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0157 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40800044b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40800044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0157

private def moves0158 : List LeafMove := [
]

private theorem ok0158 : verifySharpSlice 4 9 0x10208465 26 18 9 []
    moves0158 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0158 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208465) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0158

private def moves0159 : List LeafMove := [
]

private theorem ok0159 : verifySharpSlice 4 9 0x10208473 26 17 9 []
    moves0159 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0159 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208473) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0159

private def moves0160 : List LeafMove := [
]

private theorem ok0160 : verifySharpSlice 4 9 0x8455 26 20 9 []
    moves0160 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0160 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8455) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0160

private def moves0161 : List LeafMove := [
]

private theorem ok0161 : verifySharpSlice 4 9 0x208455 26 19 9 []
    moves0161 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0161 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208455) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0161

end IndependentCoreLight
