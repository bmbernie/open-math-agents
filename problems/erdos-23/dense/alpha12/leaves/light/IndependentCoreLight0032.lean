import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0449 : List LeafMove := [
  ⟨0x3c33cccdc, 0x30068981c9c471f0c0, 8487, 0x325407861ab9c⟩,
  ⟨0x3c33cccd6, 0x18068981c9c471f0c0, 5604, 0x2345601789bac⟩,
  ⟨0x3c33cccd5, 0x14068981c9c471f0c0, 3807, 0x2034567819abc⟩,
  ⟨0x3c33cccd3, 0xc068981c9c471f0c0, 8919, 0x325408761a9bc⟩,
  ⟨0x3c33ccccd, 0x34060981c9c471f0c0, 8487, 0x325407861ac9b⟩,
  ⟨0x3c33cccc7, 0x1c060981c9c471f0c0, 5619, 0x2435610789cab⟩,
  ⟨0x3c33ccc7c, 0x30038981c9c471f0c0, 5619, 0x2435610789bac⟩,
  ⟨0x3c33ccc79, 0x24038981c9c471f0c0, 8035, 0x2453061789bac⟩,
  ⟨0x3c33ccc75, 0x14038981c9c471f0c0, 5642, 0x204516378a9bc⟩,
  ⟨0x3c33ccc73, 0xc038981c9c471f0c0, 8040, 0x245103678b9ac⟩,
  ⟨0x3c33ccc5e, 0x38028981c9c471f0c0, 5604, 0x2345610789cab⟩,
  ⟨0x3c33ccc5d, 0x34028981c9c471f0c0, 3807, 0x2034567819acb⟩,
  ⟨0x3c33ccc5b, 0x2c028981c9c471f0c0, 8035, 0x3452061789cab⟩,
  ⟨0x3c33ccc57, 0x1c028981c9c471f0c0, 5642, 0x204516378a9cb⟩,
  ⟨0x3c33ccc3d, 0x34018981c9c471f0c0, 8919, 0x325408761a9cb⟩,
  ⟨0x3c33ccc37, 0x1c018981c9c471f0c0, 8040, 0x245103678c9ab⟩,
]

private theorem ok0449 : verifySharpSlice 4 9 0x20655 26 19 9 []
    moves0449 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0449 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20655) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20655 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0449

private def moves0450 : List LeafMove := [
  ⟨0x3c3cc3c3f, 0x3c81c19030c391f0c0, 3884, 0x32108945cab76⟩,
  ⟨0x3c3c5a5af, 0x3c8540b0a05391f0c0, 2560, 0x32108945cba76⟩,
  ⟨0x3c3c3c3cf, 0x3c864070c03391f0c0, 3884, 0x32109845cba76⟩,
]

private theorem ok0450 : verifySharpSlice 4 9 0x210400d 26 20 9 []
    moves0450 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0450 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x210400d) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x210400d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0450

private def moves0451 : List LeafMove := [
  ⟨0x3c3c33ccd, 0x34260382383391f0c0, 7404, 0x4325061789bca⟩,
  ⟨0x3c3c33cc7, 0x1c260382383391f0c0, 7404, 0x51042736ba8c9⟩,
]

private theorem ok0451 : verifySharpSlice 4 9 0x808a0d 26 19 9 []
    moves0451 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0451 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x808a0d) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x808a0d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0451

private def moves0452 : List LeafMove := [
  ⟨0x3c3c3cc3d, 0x36018181c23b91f0c0, 7400, 0x432056178bac9⟩,
  ⟨0x3c3c3cc37, 0x1e018181c23b91f0c0, 7400, 0x510247369abc8⟩,
  ⟨0x3c3c3c5ae, 0x3a0500a1c23b91f0c0, 7401, 0x423156078abc9⟩,
  ⟨0x3c3c3c5ad, 0x360500a1c23b91f0c0, 7401, 0x432056178bac9⟩,
  ⟨0x3c3c3c5ab, 0x2e0500a1c23b91f0c0, 7401, 0x501347269abc8⟩,
  ⟨0x3c3c3c5a7, 0x1e0500a1c23b91f0c0, 7401, 0x510247369bac8⟩,
  ⟨0x3c3c3c3cd, 0x36060061c23b91f0c0, 7400, 0x432056178abc9⟩,
  ⟨0x3c3c3c3c7, 0x1e060061c23b91f0c0, 7400, 0x510247369bac8⟩,
]

private theorem ok0452 : verifySharpSlice 4 9 0x80004ad 26 19 9 []
    moves0452 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0452 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80004ad) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80004ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0452

private def moves0453 : List LeafMove := [
  ⟨0x3cc3cc33d, 0x3411a061c8c86e70c0, 5244, 0x324185679bac⟩,
  ⟨0x3cc3cc337, 0x1c11a061c8c86e70c0, 5710, 0x102435876abc9⟩,
]

private theorem ok0453 : verifySharpSlice 4 9 0x480623 26 19 9 []
    moves0453 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0453 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x480623) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x480623 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0453

private def moves0454 : List LeafMove := [
  ⟨0x3ccc3c33c, 0x30218461ca338e70c0, 6892, 0x432586710ab9c⟩,
  ⟨0x3ccc3c335, 0x14218461ca338e70c0, 10333, 0x420538176ba9c⟩,
  ⟨0x3ccc3c333, 0xc218461ca338e70c0, 13160, 0x451083276ba9c⟩,
  ⟨0x16a69c95e, 0x38228521ca92cd5840, 2409, 0x3254061789cba⟩,
  ⟨0x16a69c95b, 0x2c228521ca92cd5840, 1405, 0x304521687acb9⟩,
  ⟨0x16a69c957, 0x1c228521ca92cd5840, 5706, 0x204531678bca9⟩,
  ⟨0x16a69a95e, 0x38228521aa92cd5840, 1206, 0x315402678b9ca⟩,
  ⟨0x16a69a95d, 0x34228521aa92cd5840, 1404, 0x304521687a9bc⟩,
  ⟨0x16a69a957, 0x1c228521aa92cd5840, 5458, 0x154326789bca⟩,
  ⟨0x16a69695e, 0x382285216a92cd5840, 5302, 0x214530687abc9⟩,
  ⟨0x16a69695d, 0x342285216a92cd5840, 5705, 0x204531678b9ac⟩,
  ⟨0x16a69695b, 0x2c2285216a92cd5840, 5457, 0x154326789bca⟩,
  ⟨0x16669a99e, 0x38248521aa92cb5840, 301, 0x3154062789bca⟩,
  ⟨0x16669a99d, 0x34248521aa92cb5840, 199, 0x305461278c9ba⟩,
  ⟨0x16669a997, 0x1c248521aa92cb5840, 5484, 0x154362789cba⟩,
  ⟨0x16669699e, 0x382485216a92cb5840, 8683, 0x2154306789cba⟩,
  ⟨0x16669699b, 0x2c2485216a92cb5840, 5483, 0x154362789cba⟩,
]

private theorem ok0454 : verifySharpSlice 4 9 0x81068b 26 18 9 []
    moves0454 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0454 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x81068b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x81068b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0454

end IndependentCoreLight
