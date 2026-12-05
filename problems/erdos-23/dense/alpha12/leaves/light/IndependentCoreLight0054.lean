import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0775 : List LeafMove := [
  ⟨0x3c3cc3cc1, 0x8426039834c391f0c0, 4041, 0x326459870ba1c⟩,
  ⟨0x3c3cc3c43, 0x8c22039834c391f0c0, 11728, 0x4526310987cab⟩,
  ⟨0x3c3cc34c3, 0x8c26029834c391f0c0, 11728, 0x6524310978cba⟩,
  ⟨0x3c3cc1cc3, 0x8c26039814c391f0c0, 4594, 0x326458709cba1⟩,
  ⟨0x3c3c43cc3, 0x8c260398344391f0c0, 5344, 0x264539107cb8a⟩,
  ⟨0x3c34c3cc3, 0x8c26039834c291f0c0, 5344, 0x246539108ca7b⟩,
  ⟨0x3c1cc3cc3, 0x8c26039834c390f0c0, 6701, 0x432590687c1ba⟩,
  ⟨0x3c1cc3c63, 0x8c23039834c390f0c0, 7981, 0x2451360987cba⟩,
  ⟨0x343cc3cc9, 0xa426039834c391d0c0, 398, 0x3264059871cba⟩,
  ⟨0x343cc3cc3, 0x8c26039834c391d0c0, 1248, 0x2643105987cba⟩,
  ⟨0x169669a69, 0xa42303589462d4d840, 7981, 0x1653240978cab⟩,
  ⟨0x169669669, 0xa42302d89462d4d840, 6701, 0x621590478c3ab⟩,
]

private theorem ok0775 : verifySharpSlice 4 9 0x2080e10d 26 17 9 []
    moves0775 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0775 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2080e10d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2080e10d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0775

private def moves0789 : List LeafMove := [
]

private theorem ok0789 : verifySharpSlice 4 9 0x400300b13 26 17 9 []
    moves0789 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0789 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x400300b13) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x400300b13 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0789

private def moves0792 : List LeafMove := [
  ⟨0x3c3c3ccc1, 0x804260390c23b91f0c0, 4042, 0x326458790ba1c⟩,
  ⟨0x3c3c3cc43, 0x80c220390c23b91f0c0, 11415, 0x4526391087cab⟩,
  ⟨0x3c3c3c4c3, 0x80c260290c23b91f0c0, 11415, 0x6524391087cba⟩,
  ⟨0x3c3c34cc9, 0x824260390423b91f0c0, 4512, 0x6423508719cba⟩,
  ⟨0x3c3c34cc3, 0x80c260390423b91f0c0, 5355, 0x264538107c9ba⟩,
  ⟨0x3c3c1ccc3, 0x80c260390c21b91f0c0, 3996, 0x326450978c1ba⟩,
  ⟨0x3c3c16cc9, 0x824260390621b91f0c0, 3998, 0x264350978c1ba⟩,
  ⟨0x3c343ccc3, 0x80c260390c23a91f0c0, 5671, 0x264531098c7ba⟩,
  ⟨0x3c1c3ccc3, 0x80c260390c23b90f0c0, 6308, 0x432598067c1ba⟩,
  ⟨0x3c1c3cc63, 0x80c230390c23b90f0c0, 8105, 0x2451063987cba⟩,
  ⟨0x343c96cc9, 0x824260390629b91d0c0, 443, 0x3264905781bac⟩,
  ⟨0x343c3ccc3, 0x80c260390c23b91d0c0, 1243, 0x2643109875cba⟩,
  ⟨0x169696a69, 0x824230350629ad4d840, 8105, 0x1653042987cab⟩,
  ⟨0x169696669, 0x8242302d0629ad4d840, 6308, 0x621598047c3ab⟩,
]

private theorem ok0792 : verifySharpSlice 4 9 0x20080c0ad 26 17 9 []
    moves0792 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0792 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20080c0ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20080c0ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0792

private def moves0797 : List LeafMove := [
]

private theorem ok0797 : verifySharpSlice 4 9 0x4080e08d 26 17 9 []
    moves0797 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0797 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4080e08d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4080e08d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0797

end IndependentCoreLight
