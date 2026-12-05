import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0276 : List LeafMove := [
]

private theorem ok0276 : verifySharpSlice 4 9 0x30916d 26 16 9 []
    moves0276 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0276 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x30916d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x30916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0276

private def moves0277 : List LeafMove := [
]

private theorem ok0277 : verifySharpSlice 4 9 0x810086a3 26 17 9 []
    moves0277 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0277 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x810086a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x810086a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0277

private def moves0278 : List LeafMove := [
  ⟨0x3c33c3cc, 0x700e0871c43a764c00, 3511, 0x6491075328cba⟩,
]

private theorem ok0278 : verifySharpSlice 4 9 0x1022452d 26 16 9 []
    moves0278 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0278 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1022452d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1022452d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0278

private def moves0287 : List LeafMove := [
  ⟨0x3cc33cccc, 0x30060381c63c6e70c0, 7028, 0x324658710a9cb⟩,
  ⟨0x3cc33ccc5, 0x14060381c63c6e70c0, 7038, 0x243650871a9bc⟩,
  ⟨0x3cc33ccc3, 0xc060381c63c6e70c0, 7343, 0x432658710a9bc⟩,
  ⟨0x3cc33cc5c, 0x30028381c63c6e70c0, 7038, 0x243650871a9cb⟩,
  ⟨0x3cc33cc5a, 0x28028381c63c6e70c0, 7342, 0x432658710a9cb⟩,
  ⟨0x3cc33cc59, 0x24028381c63c6e70c0, 7604, 0x43206587a91cb⟩,
  ⟨0x3cc33cc56, 0x18028381c63c6e70c0, 9670, 0x246510387a9cb⟩,
  ⟨0x3cc33cc55, 0x14028381c63c6e70c0, 7046, 0x240653871a9cb⟩,
  ⟨0x3cc33cc53, 0xc028381c63c6e70c0, 10657, 0x420653871a9cb⟩,
  ⟨0x3cc33cc3c, 0x30018381c63c6e70c0, 7343, 0x432658710a9cb⟩,
  ⟨0x3cc33cc35, 0x14018381c63c6e70c0, 10657, 0x420653871a9bc⟩,
  ⟨0x3cc33cc33, 0xc018381c63c6e70c0, 13287, 0x410653287a9cb⟩,
]

private theorem ok0287 : verifySharpSlice 4 9 0x85b3 26 18 9 []
    moves0287 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0287 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x85b3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x85b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0287

private def moves0288 : List LeafMove := [
  ⟨0x3cccc3c3d, 0x3681c19030c38e70c0, 7077, 0x324a8b90c1765⟩,
  ⟨0x3cccc3c37, 0x1e81c19030c38e70c0, 1053, 0x23410b9a8c765⟩,
  ⟨0x3ccc5a5ae, 0x3a8540b0a0538e70c0, 2749, 0x324a8b91c0765⟩,
  ⟨0x3ccc5a5ad, 0x368540b0a0538e70c0, 2749, 0x234b9a80c1765⟩,
  ⟨0x3ccc5a5ab, 0x2e8540b0a0538e70c0, 1108, 0x32410a8b9765c⟩,
  ⟨0x3ccc5a5a7, 0x1e8540b0a0538e70c0, 1108, 0x23401b9a8765c⟩,
  ⟨0x3ccc3c3cd, 0x36864070c0338e70c0, 7077, 0x324b9a80c1765⟩,
  ⟨0x3ccc3c3c7, 0x1e864070c0338e70c0, 1053, 0x23410a8b9c765⟩,
]

private theorem ok0288 : verifySharpSlice 4 9 0xa10400b 26 19 9 []
    moves0288 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0288 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xa10400b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xa10400b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0288

private def moves0293 : List LeafMove := [
]

private theorem ok0293 : verifySharpSlice 4 9 0x102085b3 26 16 9 []
    moves0293 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0293 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102085b3) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102085b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0293

private def moves0294 : List LeafMove := [
]

private theorem ok0294 : verifySharpSlice 4 9 0x520d 26 20 9 []
    moves0294 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0294 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x520d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x520d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0294

end IndependentCoreLight
