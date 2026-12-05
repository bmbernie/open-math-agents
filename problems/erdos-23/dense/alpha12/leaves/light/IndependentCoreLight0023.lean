import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0332 : List LeafMove := [
  ⟨0x3cc3c3cdc, 0x3006c19031cc6e70c0, 3043, 0x324976580ba1c⟩,
  ⟨0x3cc3c3cd6, 0x1806c19031cc6e70c0, 1060, 0x2340971658bac⟩,
  ⟨0x3cc3c3cd5, 0x1406c19031cc6e70c0, 1680, 0x2034798651abc⟩,
  ⟨0x3cc3c3cd3, 0xc06c19031cc6e70c0, 4596, 0x3240865791abc⟩,
  ⟨0x3cc3c3ccd, 0x3406419031cc6e70c0, 3043, 0x324976580ca1b⟩,
  ⟨0x3cc3c3cc7, 0x1c06419031cc6e70c0, 1111, 0x2439710658cab⟩,
  ⟨0x3cc3c3c7c, 0x3003c19031cc6e70c0, 1111, 0x2439710658bac⟩,
  ⟨0x3cc3c3c79, 0x2403c19031cc6e70c0, 1000, 0x2430917865bac⟩,
  ⟨0x3cc3c3c75, 0x1403c19031cc6e70c0, 1168, 0x2403791865abc⟩,
  ⟨0x3cc3c3c73, 0xc03c19031cc6e70c0, 1042, 0x2410937865abc⟩,
  ⟨0x3cc3c3c5e, 0x3802c19031cc6e70c0, 1060, 0x2341970658cab⟩,
  ⟨0x3cc3c3c5d, 0x3402c19031cc6e70c0, 1680, 0x2034798651acb⟩,
  ⟨0x3cc3c3c5b, 0x2c02c19031cc6e70c0, 1000, 0x3420917865cab⟩,
  ⟨0x3cc3c3c57, 0x1c02c19031cc6e70c0, 1168, 0x2403791865acb⟩,
  ⟨0x3cc3c3c3d, 0x3401c19031cc6e70c0, 4596, 0x3240865791acb⟩,
  ⟨0x3cc3c3c37, 0x1c01c19031cc6e70c0, 1042, 0x2410937865acb⟩,
]

private theorem ok0332 : verifySharpSlice 4 9 0x104073 26 19 9 []
    moves0332 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0332 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x104073) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x104073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0332

private def moves0334 : List LeafMove := [
  ⟨0x3cc3cc33d, 0x3501c060c1cc6e70c0, 5251, 0x324916578cba⟩,
  ⟨0x3cc3cc337, 0x1d01c060c1cc6e70c0, 6272, 0x102493765bac8⟩,
  ⟨0x3cc3c5aae, 0x3905414051cc6e70c0, 1421, 0x321479650bac8⟩,
  ⟨0x3cc3c5aad, 0x3505414051cc6e70c0, 1123, 0x324190765bac8⟩,
  ⟨0x3cc3c5aab, 0x2d05414051cc6e70c0, 1163, 0x3149027658bac⟩,
  ⟨0x3cc3c5aa7, 0x1d05414051cc6e70c0, 855, 0x312490765bac8⟩,
  ⟨0x3cc3c3ccd, 0x3506418031cc6e70c0, 2812, 0x32479650bac81⟩,
  ⟨0x3cc3c3cc7, 0x1d06418031cc6e70c0, 1052, 0x234910765c8ba⟩,
]

private theorem ok0334 : verifySharpSlice 4 9 0x4100073 26 19 9 []
    moves0334 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0334 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4100073) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4100073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0334

private def moves0335 : List LeafMove := [
  ⟨0x3cc33cccd, 0x340e2188c4346e70c0, 2811, 0x32487650a9cb1⟩,
  ⟨0x3cc33ccc7, 0x1c0e2188c4346e70c0, 1050, 0x234871065ca9b⟩,
]

private theorem ok0335 : verifySharpSlice 4 9 0x282113 26 19 9 []
    moves0335 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0335 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x282113) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x282113 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0335

private def moves0336 : List LeafMove := [
  ⟨0x3cc3c3ccc, 0x300e419031cc6e70c0, 3068, 0x43279865ab10c⟩,
  ⟨0x3cc3c3cc5, 0x140e419031cc6e70c0, 1673, 0x2430976581bac⟩,
  ⟨0x3cc3c3cc3, 0xc0e419031cc6e70c0, 3533, 0x4327986510abc⟩,
  ⟨0x1669a5ae9, 0x240f415051ad2b5840, 3275, 0x41372b65809ac⟩,
  ⟨0x1669a5ae5, 0x140f415051ad2b5840, 1564, 0x241870b6539ac⟩,
  ⟨0x1669a5ace, 0x380e415051ad2b5840, 2309, 0x3241976580acb⟩,
  ⟨0x1669a5acd, 0x340e415051ad2b5840, 141, 0x3241096578bca⟩,
  ⟨0x1669a5acb, 0x2c0e415051ad2b5840, 50, 0x3142096578acb⟩,
  ⟨0x1669a5ac7, 0x1c0e415051ad2b5840, 1388, 0x1243906578cba⟩,
  ⟨0x1669a5aad, 0x340d415051ad2b5840, 51, 0x3142096578abc⟩,
  ⟨0x1669a5aa7, 0x1c0d415051ad2b5840, 1101, 0x1439207658cba⟩,
  ⟨0x1669a5a6d, 0x340b415051ad2b5840, 1391, 0x1243906578bca⟩,
  ⟨0x1669a5a6b, 0x2c0b415051ad2b5840, 1143, 0x1430927658bac⟩,
  ⟨0x1669696e9, 0x240f40d0916d2b5840, 3271, 0x42173b86509ac⟩,
  ⟨0x1669696ad, 0x340d40d0916d2b5840, 1520, 0x2143098657abc⟩,
  ⟨0x1669696ab, 0x2c0d40d0916d2b5840, 1124, 0x1432097658acb⟩,
]

private theorem ok0336 : verifySharpSlice 4 9 0x304073 26 18 9 []
    moves0336 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0336 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x304073) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x304073 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0336

private def moves0338 : List LeafMove := [
]

private theorem ok0338 : verifySharpSlice 4 9 0x408002203 26 20 9 []
    moves0338 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0338 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408002203) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408002203 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0338

private def moves0339 : List LeafMove := [
]

private theorem ok0339 : verifySharpSlice 4 9 0x408000465 26 19 9 []
    moves0339 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0339 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408000465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408000465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0339

end IndependentCoreLight
