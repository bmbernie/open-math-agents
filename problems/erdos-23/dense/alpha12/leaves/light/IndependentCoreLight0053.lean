import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0766 : List LeafMove := [
]

private theorem ok0766 : verifySharpSlice 4 9 0x901508b 26 17 9 []
    moves0766 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0766 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x901508b) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x901508b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0766

private def moves0768 : List LeafMove := [
]

private theorem ok0768 : verifySharpSlice 4 9 0x908a65 26 17 9 []
    moves0768 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0768 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x908a65) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x908a65 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0768

private def moves0769 : List LeafMove := [
]

private theorem ok0769 : verifySharpSlice 4 9 0x24020665 26 17 9 []
    moves0769 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0769 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x24020665) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x24020665 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0769

private def moves0770 : List LeafMove := [
]

private theorem ok0770 : verifySharpSlice 4 9 0x20344113 26 17 9 []
    moves0770 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0770 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20344113) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20344113 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0770

private def moves0772 : List LeafMove := [
]

private theorem ok0772 : verifySharpSlice 4 9 0x98086d 26 17 9 []
    moves0772 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0772 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x98086d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x98086d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0772

private def moves0773 : List LeafMove := [
  ⟨0x3c3cc3cc1, 0x8506099031cb91f0c0, 3979, 0x632459780ab1c⟩,
  ⟨0x3c3cc3c43, 0x8d02099031cb91f0c0, 13216, 0x5642738109acb⟩,
  ⟨0x3c3cc34c3, 0x8d06089031cb91f0c0, 13123, 0x5426910387bca⟩,
  ⟨0x3c3cc1cc3, 0x8d06099011cb91f0c0, 4721, 0x432658709cba1⟩,
  ⟨0x3c3cc1c63, 0x8d03099011cb91f0c0, 8206, 0x2654013879bca⟩,
  ⟨0x3c3c49c63, 0x8d030990914b91f0c0, 5379, 0x246591307cab8⟩,
  ⟨0x3c3c43cc3, 0x8d060990314b91f0c0, 5352, 0x246593107cab8⟩,
  ⟨0x3c34c3cc3, 0x8d06099031ca91f0c0, 5341, 0x264539108cab7⟩,
  ⟨0x3c1cc3cc3, 0x8d06099031cb90f0c0, 5740, 0x324596078c1ab⟩,
  ⟨0x3c1cc36c3, 0x8d0608d031cb90f0c0, 10982, 0x2541396078cab⟩,
  ⟨0x343cc3cc9, 0xa506099031cb91d0c0, 359, 0x3264905781cab⟩,
  ⟨0x343cc3cc3, 0x8d06099031cb91d0c0, 602, 0x2643910578cab⟩,
  ⟨0x1696a56a9, 0xa50508d051aad4d840, 7979, 0x1653290487cba⟩,
  ⟨0x169669669, 0xa50308d0916ad4d840, 6770, 0x621590748c3ab⟩,
]

private theorem ok0773 : verifySharpSlice 4 9 0x2402406d 26 17 9 []
    moves0773 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0773 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2402406d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2402406d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0773

end IndependentCoreLight
