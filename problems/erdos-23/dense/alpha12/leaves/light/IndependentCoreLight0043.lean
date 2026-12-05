import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0575 : List LeafMove := [
  ⟨0x3c3c3cc3c, 0x430118381c83991f0c0, 5256, 0x324581067bca9⟩,
  ⟨0x3c3c1cc3e, 0x438118381c81991f0c0, 6437, 0x3245017c6a98b⟩,
  ⟨0x34969ccb6, 0x418158381c898d4d0c0, 162, 0x243816b075ca9⟩,
  ⟨0x343c3ccbc, 0x430158381c83991d0c0, 1186, 0x324856b107a9c⟩,
  ⟨0x16969ea96, 0x418148341e898d4d840, 7801, 0x1352840679bac⟩,
  ⟨0x16969e696, 0x4181482c1e898d4d840, 8125, 0x2153408769acb⟩,
  ⟨0x16969ae96, 0x4181483c1a898d4d840, 7801, 0x135284067ab9c⟩,
  ⟨0x169696e96, 0x4181483c16898d4d840, 8125, 0x215340876a9cb⟩,
]

private theorem ok0575 : verifySharpSlice 4 9 0x100408625 26 18 9 []
    moves0575 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0575 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x100408625) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x100408625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0575

private def moves0577 : List LeafMove := [
]

private theorem ok0577 : verifySharpSlice 4 9 0x20d215 26 18 9 []
    moves0577 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0577 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20d215) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20d215 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0577

private def moves0578 : List LeafMove := [
]

private theorem ok0578 : verifySharpSlice 4 9 0x1041520b 26 17 9 []
    moves0578 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0578 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1041520b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1041520b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0578

private def moves0584 : List LeafMove := [
]

private theorem ok0584 : verifySharpSlice 4 9 0x8502263 26 17 9 []
    moves0584 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0584 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8502263) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8502263 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0584

private def moves0586 : List LeafMove := [
]

private theorem ok0586 : verifySharpSlice 4 9 0x80314223 26 17 9 []
    moves0586 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0586 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80314223) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80314223 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0586

end IndependentCoreLight
