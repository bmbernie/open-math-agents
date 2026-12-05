import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0690 : List LeafMove := [
  ⟨0x3c33ccc3c, 0x130818381c8c471f0c0, 6977, 0x324586107cba9⟩,
  ⟨0x3c334ccbc, 0x130858381c84471f0c0, 5196, 0x2345b6710a9c8⟩,
  ⟨0x3c13ccc3e, 0x138818381c8c470f0c0, 6790, 0x32450c817a9b6⟩,
  ⟨0x16996ea96, 0x118848341e86534d840, 747, 0x3150482679cab⟩,
  ⟨0x16996e696, 0x1188482c1e86534d840, 8917, 0x2153480679cab⟩,
  ⟨0x16996ae96, 0x1188483c1a86534d840, 747, 0x315048267ac9b⟩,
  ⟨0x169966e96, 0x1188483c1686534d840, 8917, 0x215348067ac9b⟩,
]

private theorem ok0690 : verifySharpSlice 4 9 0x42008615 26 18 9 []
    moves0690 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0690 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x42008615) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x42008615 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0690

private def moves0693 : List LeafMove := [
  ⟨0x3c33ccccc, 0x230260981c1c471f0c0, 4137, 0x3264579ba810c⟩,
]

private theorem ok0693 : verifySharpSlice 4 9 0x80820455 26 18 9 []
    moves0693 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0693 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80820455) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80820455 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0693

private def moves0699 : List LeafMove := [
]

private theorem ok0699 : verifySharpSlice 4 9 0x181022a3 26 17 9 []
    moves0699 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0699 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x181022a3) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x181022a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0699

private def moves0701 : List LeafMove := [
]

private theorem ok0701 : verifySharpSlice 4 9 0x408002a63 26 17 9 []
    moves0701 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0701 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408002a63) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408002a63 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0701

private def moves0705 : List LeafMove := [
]

private theorem ok0705 : verifySharpSlice 4 9 0x8020ca25 26 17 9 []
    moves0705 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0705 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8020ca25) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8020ca25 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0705

end IndependentCoreLight
