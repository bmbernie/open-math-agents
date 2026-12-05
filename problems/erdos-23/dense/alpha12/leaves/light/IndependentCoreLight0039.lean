import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0532 : List LeafMove := [
  ⟨0x3c3c3cccc, 0x30060394c23b91f0c0, 4015, 0x3264589710acb⟩,
  ⟨0x3c3c3ccc5, 0x14060394c23b91f0c0, 3827, 0x2364508791acb⟩,
  ⟨0x3c3c3ccc3, 0xc060394c23b91f0c0, 13270, 0x5643279108abc⟩,
  ⟨0x3c3c3cc5c, 0x30028394c23b91f0c0, 3827, 0x2364508791abc⟩,
  ⟨0x3c3c3cc5a, 0x28028394c23b91f0c0, 13271, 0x5632479108acb⟩,
  ⟨0x3c3c3cc59, 0x24028394c23b91f0c0, 4367, 0x32564798a1cb⟩,
  ⟨0x3c3c3cc56, 0x18028394c23b91f0c0, 5635, 0x2645108379acb⟩,
  ⟨0x3c3c3cc55, 0x14028394c23b91f0c0, 3859, 0x2064538791acb⟩,
  ⟨0x3c3c3cc53, 0xc028394c23b91f0c0, 12796, 0x6054281973acb⟩,
  ⟨0x3c3c3cc3c, 0x30018394c23b91f0c0, 13270, 0x5643279108acb⟩,
  ⟨0x3c3c3cc35, 0x14018394c23b91f0c0, 12796, 0x6054281973abc⟩,
  ⟨0x3c3c3cc33, 0xc018394c23b91f0c0, 7262, 0x5106479832acb⟩,
]

private theorem ok0532 : verifySharpSlice 4 9 0xd0ad 26 18 9 []
    moves0532 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0532 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0xd0ad) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0xd0ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0532

private def moves0533 : List LeafMove := [
  ⟨0x3c3cc33cc, 0x300e047034cb91f0c0, 13254, 0x546321087ba9c⟩,
  ⟨0x3c3cc33c5, 0x140e047034cb91f0c0, 12954, 0x546021837b9ac⟩,
  ⟨0x3c3cc33c3, 0xc0e047034cb91f0c0, 12779, 0x546108327b9ac⟩,
  ⟨0x3c1cc33ce, 0x380e047034cb90f0c0, 8684, 0x325410876bc9a⟩,
  ⟨0x3c1cc33c7, 0x1c0e047034cb90f0c0, 5485, 0x25418376bc9a⟩,
  ⟨0x3c1c693ce, 0x380e0470946b90f0c0, 5304, 0x324510867a9cb⟩,
  ⟨0x3c1c693cb, 0x2c0e0470946b90f0c0, 5440, 0x35412876b9ca⟩,
  ⟨0x3c1c693c7, 0x1c0e0470946b90f0c0, 5459, 0x25413876b9ca⟩,
  ⟨0x343cc39ce, 0x380e053034cb91d0c0, 364, 0x3246105879bca⟩,
  ⟨0x343cc39cb, 0x2c0e053034cb91d0c0, 1208, 0x3046128579acb⟩,
  ⟨0x343cc39c7, 0x1c0e053034cb91d0c0, 9438, 0x24613857bac9⟩,
  ⟨0x343cc33cd, 0x340e047034cb91d0c0, 9441, 0x24613587bc9a⟩,
  ⟨0x343cc33cb, 0x2c0e047034cb91d0c0, 9647, 0x104638257c9ab⟩,
  ⟨0x1696699ae, 0x380d0530946ad4d840, 5207, 0x315608427cab9⟩,
  ⟨0x1696699ad, 0x340d0530946ad4d840, 5188, 0x305684217acb9⟩,
  ⟨0x1696699a7, 0x1c0d0530946ad4d840, 5686, 0x15638247bca9⟩,
  ⟨0x16966996e, 0x380b0530946ad4d840, 8530, 0x215630847bc9a⟩,
  ⟨0x16966996b, 0x2c0b0530946ad4d840, 5683, 0x15632847b9ca⟩,
]

private theorem ok0533 : verifySharpSlice 4 9 0x21412d 26 18 9 []
    moves0533 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0533 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x21412d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x21412d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0533

private def moves0537 : List LeafMove := [
  ⟨0x3c3c3ccc3, 0x80c0e0390c83991f0c0, 4274, 0x4329108675cba⟩,
  ⟨0x3c3c34ccb, 0x82c0e0390483991f0c0, 153, 0x2348c610579ba⟩,
  ⟨0x169696ea9, 0x8240d03d06898d4d840, 215, 0x3149027568acb⟩,
  ⟨0x169696e69, 0x8240b03d06898d4d840, 3747, 0x21409386a57cb⟩,
  ⟨0x169696ae9, 0x8240f03506898d4d840, 215, 0x3149027568bca⟩,
  ⟨0x1696966e9, 0x8240f02d06898d4d840, 3747, 0x21409386b57ca⟩,
]

private theorem ok0537 : verifySharpSlice 4 9 0x20020c225 26 18 9 []
    moves0537 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0537 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20020c225) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20020c225 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0537

end IndependentCoreLight
