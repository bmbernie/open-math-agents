import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0250 : List LeafMove := [
  ⟨0x3cc3cc33c, 0x30118461c1cc6e70c0, 11778, 0x45327106ba98c⟩,
  ⟨0x3cc3cc335, 0x14118461c1cc6e70c0, 12972, 0x54207631ba98c⟩,
  ⟨0x3cc3cc333, 0xc118461c1cc6e70c0, 11778, 0x5410632798bac⟩,
]

private theorem ok0250 : verifySharpSlice 4 9 0x410473 26 18 9 []
    moves0250 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0250 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x410473) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x410473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0250

private def moves0251 : List LeafMove := [
  ⟨0x3c3433ccc, 0x700e0382323a91f0c0, 11741, 0x452631098cba7⟩,
  ⟨0x343c93ccc, 0x700e0382329b91d0c0, 6801, 0x423567089cba1⟩,
  ⟨0x343c39ccc, 0x700e0382923b91d0c0, 6801, 0x423567098cba1⟩,
  ⟨0x343c33ccc, 0x700e0382323b91d0c0, 9141, 0x4256310798cba⟩,
  ⟨0x169699acc, 0x700e0342929ad4d840, 11895, 0x5437602cb981a⟩,
  ⟨0x169699aca, 0x680e0342929ad4d840, 11895, 0x5437601ca982b⟩,
  ⟨0x169699ac6, 0x580e0342929ad4d840, 11770, 0x54370216cba98⟩,
  ⟨0x169699aac, 0x700d0342929ad4d840, 11895, 0x5437601ba982c⟩,
  ⟨0x169699aa6, 0x580d0342929ad4d840, 11713, 0x4531607298cba⟩,
  ⟨0x169699a6c, 0x700b0342929ad4d840, 11770, 0x54370216bca98⟩,
  ⟨0x169699a6a, 0x680b0342929ad4d840, 11713, 0x4531607298bca⟩,
  ⟨0x169699a66, 0x580b0342929ad4d840, 11401, 0x4513260798cba⟩,
  ⟨0x1696996ac, 0x700d02c2929ad4d840, 11770, 0x54370216acb98⟩,
  ⟨0x1696996aa, 0x680d02c2929ad4d840, 11713, 0x4531607298acb⟩,
  ⟨0x1696996a6, 0x580d02c2929ad4d840, 11401, 0x4513260798cab⟩,
  ⟨0x16969966a, 0x680b02c2929ad4d840, 11401, 0x4513260798bac⟩,
  ⟨0x169699666, 0x580b02c2929ad4d840, 11715, 0x4521607398cba⟩,
]

private theorem ok0251 : verifySharpSlice 4 9 0x102088ad 26 17 9 []
    moves0251 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0251 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102088ad) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102088ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0251

private def moves0252 : List LeafMove := [
  ⟨0x3c3ccc3dc, 0x3006a061c4cb91f0c0, 4638, 0x32648750ab91c⟩,
  ⟨0x3c3ccc3d6, 0x1806a061c4cb91f0c0, 1656, 0x246310758ab9c⟩,
  ⟨0x3c3ccc3d5, 0x1406a061c4cb91f0c0, 2973, 0x246308751ab9c⟩,
  ⟨0x3c3ccc3d3, 0xc06a061c4cb91f0c0, 3031, 0x3264075819bac⟩,
  ⟨0x3c3ccc3cd, 0x34062061c4cb91f0c0, 4638, 0x32648750ac91b⟩,
  ⟨0x3c3ccc3c7, 0x1c062061c4cb91f0c0, 1655, 0x246310758ac9b⟩,
  ⟨0x3c3ccc37c, 0x3003a061c4cb91f0c0, 1655, 0x246310758ab9c⟩,
  ⟨0x3c3ccc379, 0x2403a061c4cb91f0c0, 1602, 0x246031875a9bc⟩,
  ⟨0x3c3ccc375, 0x1403a061c4cb91f0c0, 1674, 0x246031758ab9c⟩,
  ⟨0x3c3ccc373, 0xc03a061c4cb91f0c0, 1606, 0x246103875ab9c⟩,
  ⟨0x3c3ccc35e, 0x3802a061c4cb91f0c0, 1656, 0x246301758ac9b⟩,
  ⟨0x3c3ccc35d, 0x3402a061c4cb91f0c0, 2973, 0x246308751ac9b⟩,
  ⟨0x3c3ccc35b, 0x2c02a061c4cb91f0c0, 1602, 0x346021875a9cb⟩,
  ⟨0x3c3ccc357, 0x1c02a061c4cb91f0c0, 1674, 0x246031758ac9b⟩,
  ⟨0x3c3ccc33d, 0x3401a061c4cb91f0c0, 3031, 0x3264075819cab⟩,
  ⟨0x3c3ccc337, 0x1c01a061c4cb91f0c0, 1606, 0x246103875ac9b⟩,
]

private theorem ok0252 : verifySharpSlice 4 9 0x8052d 26 19 9 []
    moves0252 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0252 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8052d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8052d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0252

private def moves0254 : List LeafMove := [
  ⟨0x3cc3cc3cc, 0x30060469c9c86e70c0, 4777, 0x32475986a10cb⟩,
  ⟨0x3cc3cc3c5, 0x14060469c9c86e70c0, 3172, 0x2437059861abc⟩,
  ⟨0x3cc3cc3c3, 0xc060469c9c86e70c0, 5030, 0x4327109865acb⟩,
  ⟨0x3cc3cc35c, 0x30028469c9c86e70c0, 3172, 0x2437059861acb⟩,
  ⟨0x3cc3cc35a, 0x28028469c9c86e70c0, 5033, 0x4327109865acb⟩,
  ⟨0x3cc3cc359, 0x24028469c9c86e70c0, 4990, 0x473209865a1cb⟩,
  ⟨0x3cc3cc356, 0x18028469c9c86e70c0, 6850, 0x2475398610acb⟩,
  ⟨0x3cc3cc355, 0x14028469c9c86e70c0, 3182, 0x240735986a1cb⟩,
  ⟨0x3cc3cc353, 0xc028469c9c86e70c0, 6920, 0x4270319865abc⟩,
  ⟨0x3cc3cc33c, 0x30018469c9c86e70c0, 5030, 0x4327109865abc⟩,
  ⟨0x3cc3cc335, 0x14018469c9c86e70c0, 6920, 0x4270319865acb⟩,
  ⟨0x3cc3cc333, 0xc018469c9c86e70c0, 10367, 0x4710325986acb⟩,
]

private theorem ok0254 : verifySharpSlice 4 9 0x12663 26 18 9 []
    moves0254 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0254 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x12663) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x12663 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0254

private def moves0255 : List LeafMove := [
  ⟨0x3c3cccc3d, 0x34418981c1c991f0c0, 4454, 0x3264570bc98a1⟩,
  ⟨0x3c3cccc37, 0x1c418981c1c991f0c0, 1426, 0x24631057bca98⟩,
]

private theorem ok0255 : verifySharpSlice 4 9 0x1020465 26 19 9 []
    moves0255 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0255 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0255

end IndependentCoreLight
