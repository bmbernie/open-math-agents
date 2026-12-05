import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0341 : List LeafMove := [
  ⟨0x3cc33cccc, 0x700e2188c4346e70c0, 2705, 0x324876510a9cb⟩,
  ⟨0x16a956aec, 0x700f214864552d5840, 3809, 0x23148765b0a9c⟩,
  ⟨0x16a956ace, 0x780e214864552d5840, 3809, 0x23148765c0a9b⟩,
]

private theorem ok0341 : verifySharpSlice 4 9 0x10282113 26 18 9 []
    moves0341 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0341 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10282113) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10282113 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0341

private def moves0344 : List LeafMove := [
  ⟨0x3c33cccdc, 0x30068381ccc471f0c0, 9219, 0x325480761ba9c⟩,
  ⟨0x3c33cccd6, 0x18068381ccc471f0c0, 5633, 0x243510768ba9c⟩,
  ⟨0x3c33cccd5, 0x14068381ccc471f0c0, 3806, 0x203457681a9bc⟩,
  ⟨0x3c33cccd3, 0xc068381ccc471f0c0, 8918, 0x325408761a9bc⟩,
  ⟨0x3c33ccccd, 0x34060381ccc471f0c0, 9219, 0x325480761ca9b⟩,
  ⟨0x3c33cccc7, 0x1c060381ccc471f0c0, 5632, 0x243510768ca9b⟩,
  ⟨0x3c33ccc7c, 0x30038381ccc471f0c0, 5632, 0x243510768ba9c⟩,
  ⟨0x3c33ccc79, 0x24038381ccc471f0c0, 8036, 0x245301768a9bc⟩,
  ⟨0x3c33ccc75, 0x14038381ccc471f0c0, 5639, 0x204513768a9bc⟩,
  ⟨0x3c33ccc73, 0xc038381ccc471f0c0, 8039, 0x245103768ba9c⟩,
  ⟨0x3c33ccc5e, 0x38028381ccc471f0c0, 5633, 0x243501768ca9b⟩,
  ⟨0x3c33ccc5d, 0x34028381ccc471f0c0, 3806, 0x203457681a9cb⟩,
  ⟨0x3c33ccc5b, 0x2c028381ccc471f0c0, 8036, 0x345201768a9cb⟩,
  ⟨0x3c33ccc57, 0x1c028381ccc471f0c0, 5639, 0x204513768a9cb⟩,
  ⟨0x3c33ccc3d, 0x34018381ccc471f0c0, 8918, 0x325408761a9cb⟩,
  ⟨0x3c33ccc37, 0x1c018381ccc471f0c0, 8039, 0x245103768ca9b⟩,
]

private theorem ok0344 : verifySharpSlice 4 9 0x8715 26 19 9 []
    moves0344 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0344 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8715) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8715 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0344

private def moves0345 : List LeafMove := [
  ⟨0x3c3ccc33d, 0x34119061c1c991f0c0, 7145, 0x43250671abc98⟩,
  ⟨0x3c3ccc337, 0x1c119061c1c991f0c0, 7403, 0x5102476398acb⟩,
]

private theorem ok0345 : verifySharpSlice 4 9 0x440465 26 19 9 []
    moves0345 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0345 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x440465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x440465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0345

private def moves0346 : List LeafMove := [
  ⟨0x3ccc333cc, 0x300e04623c338e70c0, 6891, 0x432587610a9bc⟩,
  ⟨0x3ccc333c5, 0x140e04623c338e70c0, 10332, 0x420538176a9bc⟩,
  ⟨0x3ccc333c3, 0xc0e04623c338e70c0, 13151, 0x451083276a9bc⟩,
  ⟨0x16aa599c7, 0x1c0e05229c534d5840, 689, 0x305421876bca9⟩,
  ⟨0x16aa5996e, 0x380b05229c534d5840, 522, 0x351402876bca9⟩,
  ⟨0x16aa5996d, 0x340b05229c534d5840, 690, 0x305421876cba9⟩,
  ⟨0x16aa59967, 0x1c0b05229c534d5840, 5508, 0x51432768bca9⟩,
  ⟨0x1666999ae, 0x380d05229c92cb5840, 282, 0x315402768a9bc⟩,
  ⟨0x1666999ad, 0x340d05229c92cb5840, 200, 0x305412768cba9⟩,
  ⟨0x1666999a7, 0x1c0d05229c92cb5840, 5454, 0x15432768ba9c⟩,
  ⟨0x16669996e, 0x380b05229c92cb5840, 12999, 0x521430768bca9⟩,
  ⟨0x16669996b, 0x2c0b05229c92cb5840, 5453, 0x15432768ba9c⟩,
]

private theorem ok0346 : verifySharpSlice 4 9 0x210b0b 26 18 9 []
    moves0346 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0346 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x210b0b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x210b0b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0346

private def moves0347 : List LeafMove := [
]

private theorem ok0347 : verifySharpSlice 4 9 0x40800088b 26 19 9 []
    moves0347 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0347 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40800088b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40800088b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0347

private def moves0348 : List LeafMove := [
  ⟨0x3cc333ccc, 0x700e118232386e70c0, 6823, 0x4325761098acb⟩,
  ⟨0x16a599ae6, 0x580f11429298ad5840, 506, 0x35140726bca98⟩,
  ⟨0x16a599a6e, 0x780b11429298ad5840, 506, 0x35140726cba98⟩,
  ⟨0x1669996ea, 0x680f10c292992b5840, 1204, 0x31540276ba98c⟩,
  ⟨0x1669996e6, 0x580f10c292992b5840, 13026, 0x5214037b6c98a⟩,
  ⟨0x1669996ae, 0x780d10c292992b5840, 1204, 0x31540276ca98b⟩,
  ⟨0x16699966e, 0x780b10c292992b5840, 13026, 0x5214037c6b98a⟩,
]

private theorem ok0348 : verifySharpSlice 4 9 0x102408a3 26 18 9 []
    moves0348 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0348 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102408a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102408a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0348

end IndependentCoreLight
