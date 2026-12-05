import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0093 : List LeafMove := [
  ⟨0x7e381f81d8, 0x2062038f18778f038000, 7558, 0x6b987a435c210⟩,
  ⟨0x7e381f80f8, 0x20e2018f18778f038000, 10514, 0x69a87c543b102⟩,
  ⟨0x7e381f80dc, 0x2072018f18778f038000, 10513, 0x69a87c43b5102⟩,
  ⟨0x7e381d88dc, 0x2072118b18778f038000, 7071, 0x69b87c43a5102⟩,
  ⟨0x7e381d81f8, 0x20e2038b18778f038000, 7070, 0x69b8743ca5210⟩,
  ⟨0x7e380f81f8, 0x20e2038f18378f038000, 10511, 0x6b87a9543c102⟩,
  ⟨0x7e181f81f8, 0x20e2038f18758f038000, 7068, 0x6b97a43c85210⟩,
  ⟨0x76381f81f8, 0x20e2038f18778b038000, 7068, 0x6b98a43c75210⟩,
  ⟨0x371c8ec4ec, 0x20b2098d9a35cb818000, 4240, 0x9b6a87c324510⟩,
  ⟨0x371c8dc8dc, 0x2072118b9a35cb818000, 13031, 0x687ab9c432105⟩,
]

private theorem ok0093 : verifySharpSlice 6 7 0x104073 27 20 7 []
    moves0093 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0093 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x104073) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x104073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0093

private def moves0094 : List LeafMove := [
  ⟨0x7e071d8e38, 0x1e03c6308787f038000, 11932, 0x6798cb43a5210⟩,
  ⟨0x76238dce38, 0x1e03c638a3a3b038000, 3786, 0x698a7543cb102⟩,
  ⟨0x76071f8e38, 0x1e03c6708787b038000, 3851, 0x698a743cb5210⟩,
  ⟨0x37238dcb34, 0x1d036638a3a3b818000, 10592, 0x7a6985cb21043⟩,
  ⟨0x37238dcb2c, 0x1b036638a3a3b818000, 10627, 0x7a6985cb32104⟩,
  ⟨0x37238dcb1c, 0x17036638a3a3b818000, 10721, 0x7a698cb325104⟩,
  ⟨0x37238dc72c, 0x1b02e638a3a3b818000, 10721, 0x7a698bc325104⟩,
  ⟨0x37238dc71c, 0x1702e638a3a3b818000, 10737, 0x7a698cb432105⟩,
]

private theorem ok0094 : verifySharpSlice 6 7 0x8715 27 20 7 []
    moves0094 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0094 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x8715) 27 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x8715 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0094

private def moves0095 : List LeafMove := [
]

private theorem ok0095 : verifySharpSlice 6 7 0x10010d 27 22 7 []
    moves0095 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0095 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x10010d) 27 22) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x10010d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0095

private def moves0096 : List LeafMove := [
  ⟨0x7e38e071c7, 0x81c8390e7878f038000, 13179, 0x6987cba210543⟩,
]

private theorem ok0096 : verifySharpSlice 6 7 0x4108b 27 21 7 []
    moves0096 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0096 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x4108b) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x4108b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0096

private def moves0097 : List LeafMove := [
  ⟨0x7e07e07e38, 0x10e03c40f3887f038000, 6944, 0x8a697543cb210⟩,
]

private theorem ok0097 : verifySharpSlice 6 7 0x80625 27 21 7 []
    moves0097 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0097 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 6 (matrix 7 0x80625) 27 21) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 6 7 0x80625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0097

end IndependentCoreLight
