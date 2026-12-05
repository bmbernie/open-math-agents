import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0614 : List LeafMove := [
  ⟨0x3c3cc3ccc, 0x3006418235cb91f0c0, 4612, 0x3264587910acb⟩,
  ⟨0x3c3cc3cc5, 0x1406418235cb91f0c0, 3828, 0x2364509871acb⟩,
  ⟨0x3c3cc3cc3, 0xc06418235cb91f0c0, 9166, 0x6453287109abc⟩,
  ⟨0x3c3cc3c5c, 0x3002c18235cb91f0c0, 3828, 0x2364509871abc⟩,
  ⟨0x3c3cc3c5a, 0x2802c18235cb91f0c0, 9165, 0x6453287109acb⟩,
  ⟨0x3c3cc3c59, 0x2402c18235cb91f0c0, 4368, 0x32564879a1cb⟩,
  ⟨0x3c3cc3c56, 0x1802c18235cb91f0c0, 5636, 0x2645103987acb⟩,
  ⟨0x3c3cc3c55, 0x1402c18235cb91f0c0, 3860, 0x2064539871acb⟩,
  ⟨0x3c3cc3c53, 0xc02c18235cb91f0c0, 10607, 0x5064218739abc⟩,
  ⟨0x3c3cc3c3c, 0x3001c18235cb91f0c0, 9166, 0x6453287109acb⟩,
  ⟨0x3c3cc3c35, 0x1401c18235cb91f0c0, 10607, 0x5064218739acb⟩,
  ⟨0x3c3cc3c33, 0xc01c18235cb91f0c0, 10909, 0x6410587329acb⟩,
]

private theorem ok0614 : verifySharpSlice 4 9 0x10096d 26 18 9 []
    moves0614 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0614 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10096d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10096d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0614

private def moves0622 : List LeafMove := [
]

private theorem ok0622 : verifySharpSlice 4 9 0x40d273 26 16 9 []
    moves0622 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0622 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40d273) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40d273 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0622

private def moves0625 : List LeafMove := [
]

private theorem ok0625 : verifySharpSlice 4 9 0x14096d 26 17 9 []
    moves0625 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0625 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x14096d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x14096d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0625

private def moves0628 : List LeafMove := [
]

private theorem ok0628 : verifySharpSlice 4 9 0x222aa3 26 17 9 []
    moves0628 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0628 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x222aa3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x222aa3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0628

private def moves0633 : List LeafMove := [
  ⟨0x3c3c3c3cd, 0x340e4070c83991f0c0, 2341, 0x3204198657abc⟩,
  ⟨0x3c3c3c3c7, 0x1c0e4070c83991f0c0, 2341, 0x1029345786bac⟩,
]

private theorem ok0633 : verifySharpSlice 4 9 0x304225 26 19 9 []
    moves0633 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0633 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x304225) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x304225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0633

private def moves0635 : List LeafMove := [
  ⟨0x3c3c3cc3d, 0x36018194c83391f0c0, 671, 0x321975864abc⟩,
  ⟨0x3c3c3cc37, 0x1e018194c83391f0c0, 671, 0x2103864975bac⟩,
  ⟨0x3c3c3c5ae, 0x3a0500b4c83391f0c0, 4568, 0x2310975864bac⟩,
  ⟨0x3c3c3c5ad, 0x360500b4c83391f0c0, 4568, 0x3201975864abc⟩,
  ⟨0x3c3c3c5ab, 0x2e0500b4c83391f0c0, 4568, 0x132864975bac⟩,
  ⟨0x3c3c3c5a7, 0x1e0500b4c83391f0c0, 4568, 0x1023864975abc⟩,
  ⟨0x3c3c3c3cd, 0x36060074c83391f0c0, 671, 0x321975864bac⟩,
  ⟨0x3c3c3c3c7, 0x1e060074c83391f0c0, 671, 0x2103864975abc⟩,
]

private theorem ok0635 : verifySharpSlice 4 9 0x800520d 26 19 9 []
    moves0635 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0635 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800520d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800520d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0635

end IndependentCoreLight
