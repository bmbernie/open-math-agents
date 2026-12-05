import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0590 : List LeafMove := [
]

private theorem ok0590 : verifySharpSlice 4 9 0x4114073 26 17 9 []
    moves0590 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0590 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4114073) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4114073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0590

private def moves0595 : List LeafMove := [
  ⟨0x3c3cc3cc1, 0x10040e419034cb91f0c0, 1412, 0x46329875a0b1c⟩,
  ⟨0x3c3cc3c43, 0x100c0a419034cb91f0c0, 2651, 0x46293758a10cb⟩,
  ⟨0x3c3cc34c9, 0x10240e409034cb91f0c0, 2842, 0x432690758cab1⟩,
  ⟨0x3c3cc34c3, 0x100c0e409034cb91f0c0, 589, 0x2463910875cab⟩,
  ⟨0x3c3cc1cc3, 0x100c0e419014cb91f0c0, 2494, 0x4632a0875c19b⟩,
  ⟨0x3c3cc16c9, 0x10240e40d014cb91f0c0, 1759, 0x3462a0875b9c1⟩,
  ⟨0x3c3c496c9, 0x10240e40d0944b91f0c0, 1537, 0x3462a09758b1c⟩,
  ⟨0x3c3c43cc3, 0x100c0e4190344b91f0c0, 720, 0x2641093a75cb8⟩,
  ⟨0x3c34c3cc3, 0x100c0e419034ca91f0c0, 1235, 0x246310a985c7b⟩,
  ⟨0x3c1cc3cc3, 0x100c0e419034cb90f0c0, 2351, 0x4329a06875c1b⟩,
  ⟨0x3c1c696c9, 0x10240e40d0946b90f0c0, 2486, 0x432a806759bc1⟩,
  ⟨0x343cc3cc3, 0x100c0e419034cb91d0c0, 1235, 0x246310a987c5b⟩,
  ⟨0x1696696a9, 0x10240d40d0946ad4d840, 2413, 0x16340a29875cb⟩,
  ⟨0x169669669, 0x10240b40d0946ad4d840, 2568, 0x621a904875c3b⟩,
]

private theorem ok0595 : verifySharpSlice 4 9 0x40030412d 26 17 9 []
    moves0595 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0595 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40030412d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40030412d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0595

private def moves0600 : List LeafMove := [
]

private theorem ok0600 : verifySharpSlice 4 9 0x10344125 26 17 9 []
    moves0600 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0600 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10344125) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10344125 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0600

private def moves0602 : List LeafMove := [
]

private theorem ok0602 : verifySharpSlice 4 9 0x1506d 26 18 9 []
    moves0602 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0602 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1506d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1506d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0602

private def moves0603 : List LeafMove := [
]

private theorem ok0603 : verifySharpSlice 4 9 0x20d0b3 26 17 9 []
    moves0603 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0603 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20d0b3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20d0b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0603

private def moves0605 : List LeafMove := [
]

private theorem ok0605 : verifySharpSlice 4 9 0x1020d215 26 17 9 []
    moves0605 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0605 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020d215) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020d215 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0605

end IndependentCoreLight
