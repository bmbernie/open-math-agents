import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0362 : List LeafMove := [
  ⟨0x3cc3c3cc4, 0x500e119238c86e70c0, 2931, 0x2437958610bac⟩,
  ⟨0x3cc3c3c4c, 0x700a119238c86e70c0, 2931, 0x2437958610cab⟩,
  ⟨0x3cc3c34cc, 0x700e109238c86e70c0, 2236, 0x42379865cb10a⟩,
  ⟨0x3cc343ccc, 0x700e119238486e70c0, 2814, 0x4237956810cba⟩,
  ⟨0x3cc1c3ccc, 0x700e119238c82e70c0, 6811, 0x32467859acb01⟩,
  ⟨0x3cc1c36cc, 0x700e10d238c82e70c0, 2710, 0x42397658a01cb⟩,
  ⟨0x3c43c3ccc, 0x700e119238c86a70c0, 2699, 0x243795810cb6a⟩,
  ⟨0x34c3c3ccc, 0x700e119238c86e50c0, 2695, 0x2473986105acb⟩,
  ⟨0x1669696ac, 0x700d10d298692b5840, 392, 0x421739865acb0⟩,
  ⟨0x1669696aa, 0x680d10d298692b5840, 1613, 0x1472396850cba⟩,
  ⟨0x1669696a6, 0x580d10d298692b5840, 2942, 0x1274965803cab⟩,
  ⟨0x16696966a, 0x680b10d298692b5840, 2942, 0x1274965803bac⟩,
  ⟨0x166969666, 0x580b10d298692b5840, 4702, 0x21478569acb03⟩,
]

private theorem ok0362 : verifySharpSlice 4 9 0x10244a23 26 17 9 []
    moves0362 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0362 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10244a23) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10244a23 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0362

private def moves0364 : List LeafMove := [
  ⟨0x3c3cc3cc4, 0x500e419034cb91f0c0, 2927, 0x2463987510abc⟩,
  ⟨0x3c3cc3c4c, 0x700a419034cb91f0c0, 2927, 0x2463987510acb⟩,
  ⟨0x3c3cc34cc, 0x700e409034cb91f0c0, 2821, 0x4263875910cba⟩,
  ⟨0x3c3cc16cc, 0x700e40d014cb91f0c0, 4599, 0x2463875901acb⟩,
  ⟨0x3c3c496cc, 0x700e40d0944b91f0c0, 2790, 0x243697508a1cb⟩,
  ⟨0x3c3c43ccc, 0x700e4190344b91f0c0, 2789, 0x4236975810acb⟩,
  ⟨0x3c34c3ccc, 0x700e419034ca91f0c0, 2693, 0x246398510acb7⟩,
  ⟨0x3c1cc3ccc, 0x700e419034cb90f0c0, 7398, 0x32475689cba01⟩,
  ⟨0x3c1c696cc, 0x700e40d0946b90f0c0, 2719, 0x42386759a01cb⟩,
  ⟨0x343cc3ccc, 0x700e419034cb91d0c0, 2693, 0x246398710acb5⟩,
  ⟨0x1696696ac, 0x700d40d0946ad4d840, 383, 0x421639875a0cb⟩,
  ⟨0x1696696aa, 0x680d40d0946ad4d840, 1614, 0x1462397580cba⟩,
  ⟨0x1696696a6, 0x580d40d0946ad4d840, 2965, 0x1642975803bca⟩,
  ⟨0x16966966a, 0x680b40d0946ad4d840, 2965, 0x1642975803cba⟩,
  ⟨0x169669666, 0x580b40d0946ad4d840, 4703, 0x21468759acb03⟩,
]

private theorem ok0364 : verifySharpSlice 4 9 0x1030412d 26 17 9 []
    moves0364 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0364 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1030412d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1030412d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0364

private def moves0367 : List LeafMove := [
]

private theorem ok0367 : verifySharpSlice 4 9 0x4406a3 26 18 9 []
    moves0367 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0367 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4406a3) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4406a3 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0367

private def moves0368 : List LeafMove := [
]

private theorem ok0368 : verifySharpSlice 4 9 0x212665 26 17 9 []
    moves0368 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0368 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x212665) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x212665 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0368

end IndependentCoreLight
