import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0873 : List LeafMove := [
]

private theorem ok0873 : verifySharpSlice 4 9 0x2890420b 26 17 9 []
    moves0873 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0873 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2890420b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2890420b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0873

private def moves0874 : List LeafMove := [
]

private theorem ok0874 : verifySharpSlice 4 9 0x80010c0ad 26 17 9 []
    moves0874 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0874 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80010c0ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80010c0ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0874

private def moves0876 : List LeafMove := [
]

private theorem ok0876 : verifySharpSlice 4 9 0x80224515 26 17 9 []
    moves0876 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0876 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80224515) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80224515 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0876

private def moves0887 : List LeafMove := [
]

private theorem ok0887 : verifySharpSlice 4 9 0x21204ad 26 17 9 []
    moves0887 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0887 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x21204ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x21204ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0887

private def moves0888 : List LeafMove := [
]

private theorem ok0888 : verifySharpSlice 4 9 0x80001506d 26 17 9 []
    moves0888 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0888 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80001506d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80001506d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0888

private def moves0919 : List LeafMove := [
]

private theorem ok0919 : verifySharpSlice 4 9 0x828104223 26 17 9 []
    moves0919 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0919 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x828104223) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x828104223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0919

end IndependentCoreLight
