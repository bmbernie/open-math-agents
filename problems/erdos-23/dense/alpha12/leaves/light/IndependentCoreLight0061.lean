import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0929 : List LeafMove := [
]

private theorem ok0929 : verifySharpSlice 4 9 0xa081002a3 26 17 9 []
    moves0929 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0929 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xa081002a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xa081002a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0929

private def moves0938 : List LeafMove := [
]

private theorem ok0938 : verifySharpSlice 4 9 0x1020844b 27 19 9 []
    moves0938 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0938 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020844b) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0938

private def moves0939 : List LeafMove := [
]

private theorem ok0939 : verifySharpSlice 4 9 0x2020844b 27 19 9 []
    moves0939 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0939 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2020844b) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2020844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0939

private def moves0940 : List LeafMove := [
]

private theorem ok0940 : verifySharpSlice 4 9 0x208473 27 19 9 []
    moves0940 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0940 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x208473) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x208473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0940

private def moves0941 : List LeafMove := [
]

private theorem ok0941 : verifySharpSlice 4 9 0x10208465 27 19 9 []
    moves0941 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0941 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208465) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0941

private def moves0942 : List LeafMove := [
]

private theorem ok0942 : verifySharpSlice 4 9 0x10208473 27 18 9 []
    moves0942 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0942 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208473) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0942

private def moves0943 : List LeafMove := [
]

private theorem ok0943 : verifySharpSlice 4 9 0x10208455 27 19 9 []
    moves0943 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0943 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208455) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0943

private def moves0944 : List LeafMove := [
]

private theorem ok0944 : verifySharpSlice 4 9 0x856d 27 19 9 []
    moves0944 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0944 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x856d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0944

private def moves0945 : List LeafMove := [
]

private theorem ok0945 : verifySharpSlice 4 9 0x20852d 27 19 9 []
    moves0945 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0945 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20852d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0945

private def moves0946 : List LeafMove := [
]

private theorem ok0946 : verifySharpSlice 4 9 0x20856d 27 18 9 []
    moves0946 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0946 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20856d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0946

private def moves0947 : List LeafMove := [
]

private theorem ok0947 : verifySharpSlice 4 9 0x10208525 27 19 9 []
    moves0947 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0947 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208525) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208525 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0947

private def moves0948 : List LeafMove := [
]

private theorem ok0948 : verifySharpSlice 4 9 0x1020852d 27 18 9 []
    moves0948 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0948 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020852d) 27 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020852d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0948

private def moves0949 : List LeafMove := [
]

private theorem ok0949 : verifySharpSlice 4 9 0x1020856d 27 17 9 []
    moves0949 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0949 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020856d) 27 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0949

private def moves0950 : List LeafMove := [
]

private theorem ok0950 : verifySharpSlice 4 9 0x10208495 27 19 9 []
    moves0950 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0950 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208495) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208495 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0950

private def moves0951 : List LeafMove := [
]

private theorem ok0951 : verifySharpSlice 4 9 0x156d 27 19 9 []
    moves0951 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0951 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x156d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x156d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0951

private def moves0952 : List LeafMove := [
]

private theorem ok0952 : verifySharpSlice 4 9 0x2056d 27 19 9 []
    moves0952 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0952 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2056d) 27 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0952

end IndependentCoreLight
