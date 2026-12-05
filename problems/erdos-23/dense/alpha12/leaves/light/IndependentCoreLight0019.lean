import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0296 : List LeafMove := [
  ⟨0x3cc3c3cdc, 0x3006839438c46e70c0, 6441, 0x324897650ba1c⟩,
  ⟨0x3cc3c3cd6, 0x1806839438c46e70c0, 1059, 0x2340971865abc⟩,
  ⟨0x3cc3c3cd5, 0x1406839438c46e70c0, 1679, 0x2034978651abc⟩,
  ⟨0x3cc3c3cd3, 0xc06839438c46e70c0, 4595, 0x3240865971abc⟩,
  ⟨0x3cc3c3ccd, 0x3406039438c46e70c0, 6441, 0x324897650ca1b⟩,
  ⟨0x3cc3c3cc7, 0x1c06039438c46e70c0, 1109, 0x2439710865cab⟩,
  ⟨0x3cc3c3c7c, 0x3003839438c46e70c0, 1109, 0x2439710865bac⟩,
  ⟨0x3cc3c3c79, 0x2403839438c46e70c0, 1035, 0x2403197865abc⟩,
  ⟨0x3cc3c3c75, 0x1403839438c46e70c0, 1166, 0x2403971865bac⟩,
  ⟨0x3cc3c3c73, 0xc03839438c46e70c0, 1038, 0x2410397865bac⟩,
  ⟨0x3cc3c3c5e, 0x3802839438c46e70c0, 1059, 0x2341970865acb⟩,
  ⟨0x3cc3c3c5d, 0x3402839438c46e70c0, 1679, 0x2034978651acb⟩,
  ⟨0x3cc3c3c5b, 0x2c02839438c46e70c0, 1035, 0x3402197865acb⟩,
  ⟨0x3cc3c3c57, 0x1c02839438c46e70c0, 1166, 0x2403971865cab⟩,
  ⟨0x3cc3c3c3d, 0x3401839438c46e70c0, 4595, 0x3240865971acb⟩,
  ⟨0x3cc3c3c37, 0x1c01839438c46e70c0, 1038, 0x2410397865cab⟩,
]

private theorem ok0296 : verifySharpSlice 4 9 0xd213 26 19 9 []
    moves0296 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0296 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xd213) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xd213 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0296

private def moves0297 : List LeafMove := [
  ⟨0x3cc3c3ccc, 0x3006039231cc6e70c0, 7588, 0x32458697a10cb⟩,
  ⟨0x3cc3c3cc5, 0x1406039231cc6e70c0, 6019, 0x2435097861abc⟩,
  ⟨0x3cc3c3cc3, 0xc06039231cc6e70c0, 6604, 0x4325971086acb⟩,
  ⟨0x3cc3c3c5c, 0x3002839231cc6e70c0, 6019, 0x2435097861acb⟩,
  ⟨0x3cc3c3c5a, 0x2802839231cc6e70c0, 6613, 0x4325971086acb⟩,
  ⟨0x3cc3c3c59, 0x2402839231cc6e70c0, 7337, 0x432059786a1cb⟩,
  ⟨0x3cc3c3c56, 0x1802839231cc6e70c0, 10539, 0x2458610973acb⟩,
  ⟨0x3cc3c3c55, 0x1402839231cc6e70c0, 6028, 0x2405397861acb⟩,
  ⟨0x3cc3c3c53, 0xc02839231cc6e70c0, 10126, 0x4205397186acb⟩,
  ⟨0x3cc3c3c3c, 0x3001839231cc6e70c0, 6604, 0x4325971086abc⟩,
  ⟨0x3cc3c3c35, 0x1401839231cc6e70c0, 10126, 0x4205397186abc⟩,
  ⟨0x3cc3c3c33, 0xc01839231cc6e70c0, 13108, 0x4105973286acb⟩,
]

private theorem ok0297 : verifySharpSlice 4 9 0xc873 26 18 9 []
    moves0297 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0297 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xc873) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xc873 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0297

private def moves0298 : List LeafMove := [
  ⟨0x3c3c3cccd, 0x340e0390c83991f0c0, 6335, 0x32478650c9ba1⟩,
  ⟨0x3c3c3ccc7, 0x1c0e0390c83991f0c0, 1051, 0x234810657cba9⟩,
]

private theorem ok0298 : verifySharpSlice 4 9 0x20c225 26 19 9 []
    moves0298 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0298 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20c225) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20c225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0298

private def moves0299 : List LeafMove := [
  ⟨0x3cc33cccc, 0x300e0390c23c6e70c0, 7256, 0x4325687ba910c⟩,
  ⟨0x3cc33ccc5, 0x140e0390c23c6e70c0, 6442, 0x4235786091bac⟩,
  ⟨0x3cc33ccc3, 0xc0e0390c23c6e70c0, 6499, 0x4325786109bac⟩,
  ⟨0x166996acd, 0x340e0350629d2b5840, 5542, 0x234518076c9ab⟩,
  ⟨0x166996acb, 0x2c0e0350629d2b5840, 5542, 0x134528076c9ba⟩,
  ⟨0x166996ac7, 0x1c0e0350629d2b5840, 5581, 0x214538076c9ba⟩,
  ⟨0x166996aad, 0x340d0350629d2b5840, 5229, 0x134528076c9ba⟩,
  ⟨0x166996a6d, 0x340b0350629d2b5840, 5261, 0x124538076c9ba⟩,
  ⟨0x1669966ad, 0x340d02d0629d2b5840, 5261, 0x124538076c9ab⟩,
]

private theorem ok0299 : verifySharpSlice 4 9 0x20c0b3 26 18 9 []
    moves0299 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0299 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20c0b3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20c0b3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0299

end IndependentCoreLight
