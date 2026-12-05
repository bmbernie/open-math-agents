import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0300 : List LeafMove := [
  ⟨0x3cc3c3ccc, 0x300e039438c46e70c0, 2238, 0x43297865ba10c⟩,
  ⟨0x3cc3c3cc5, 0x140e039438c46e70c0, 1668, 0x2430978651bac⟩,
  ⟨0x3cc3c3cc3, 0xc0e039438c46e70c0, 2220, 0x4329786510bac⟩,
  ⟨0x166969ea9, 0x240d03d498652b5840, 7571, 0x413a6589702bc⟩,
  ⟨0x166969ea5, 0x140d03d498652b5840, 1692, 0x214970865a3bc⟩,
  ⟨0x166969e69, 0x240b03d498652b5840, 7611, 0x42165a80397bc⟩,
  ⟨0x166969ae9, 0x240f035498652b5840, 7571, 0x413b6589702ac⟩,
  ⟨0x166969ae5, 0x140f035498652b5840, 1692, 0x214970865b3ac⟩,
  ⟨0x166969ace, 0x380e035498652b5840, 4186, 0x3421978650cba⟩,
  ⟨0x166969acd, 0x340e035498652b5840, 135, 0x3240186597abc⟩,
  ⟨0x166969acb, 0x2c0e035498652b5840, 135, 0x3140286597bac⟩,
  ⟨0x166969ac7, 0x1c0e035498652b5840, 3991, 0x4213086597cba⟩,
  ⟨0x166969aad, 0x340d035498652b5840, 142, 0x3140286597bac⟩,
  ⟨0x166969aa7, 0x1c0d035498652b5840, 1119, 0x1432097865cba⟩,
  ⟨0x166969a6d, 0x340b035498652b5840, 4002, 0x4123086597bca⟩,
  ⟨0x166969a6b, 0x2c0b035498652b5840, 1137, 0x1430297865bac⟩,
  ⟨0x1669696e9, 0x240f02d498652b5840, 7611, 0x42165b80397ac⟩,
  ⟨0x1669696ad, 0x340d02d498652b5840, 4002, 0x4123086597acb⟩,
  ⟨0x1669696ab, 0x2c0d02d498652b5840, 1137, 0x1430297865abc⟩,
]

private theorem ok0300 : verifySharpSlice 4 9 0x20d213 26 18 9 []
    moves0300 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0300 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20d213) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20d213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0300

private def moves0302 : List LeafMove := [
]

private theorem ok0302 : verifySharpSlice 4 9 0x40408400b 26 19 9 []
    moves0302 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0302 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40408400b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40408400b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0302

private def moves0303 : List LeafMove := [
  ⟨0x3c33ccccc, 0x700e0388c4c471f0c0, 6474, 0x432576cba9810⟩,
]

private theorem ok0303 : verifySharpSlice 4 9 0x1020a115 26 18 9 []
    moves0303 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0303 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020a115) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020a115 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0303

private def moves0304 : List LeafMove := [
  ⟨0x3c3c3cccc, 0x700e0390c83991f0c0, 6688, 0x3247658109cba⟩,
  ⟨0x169696eac, 0x700d03d06898d4d840, 445, 0x43218675a90cb⟩,
  ⟨0x169696aec, 0x700f03506898d4d840, 445, 0x43218675b90ca⟩,
  ⟨0x169696ace, 0x780e03506898d4d840, 445, 0x43218675c90ba⟩,
]

private theorem ok0304 : verifySharpSlice 4 9 0x1020c225 26 18 9 []
    moves0304 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0304 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020c225) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020c225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0304

end IndependentCoreLight
