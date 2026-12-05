import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0178 : List LeafMove := [
  ⟨0x3c333cccc, 0x700e0381c23471f0c0, 11948, 0x453210876cba9⟩,
]

private theorem ok0178 : verifySharpSlice 4 9 0x10208495 26 18 9 []
    moves0178 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0178 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10208495) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10208495 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0178

private def moves0180 : List LeafMove := [
  ⟨0x3c3ccccc3, 0xc060981c5cb91f0c0, 4639, 0x326487510a9cb⟩,
  ⟨0x3c3cccc5a, 0x28028981c5cb91f0c0, 4646, 0x326487510a9cb⟩,
  ⟨0x3c3cccc59, 0x24028981c5cb91f0c0, 3566, 0x32640875a91cb⟩,
  ⟨0x3c3cccc56, 0x18028981c5cb91f0c0, 4670, 0x264387510a9cb⟩,
  ⟨0x3c3cccc55, 0x14028981c5cb91f0c0, 3578, 0x26430875a91cb⟩,
  ⟨0x3c3cccc53, 0xc028981c5cb91f0c0, 3047, 0x264308751a9cb⟩,
  ⟨0x3c3cccc3c, 0x30018981c5cb91f0c0, 4639, 0x326487510a9bc⟩,
  ⟨0x3c3cccc35, 0x14018981c5cb91f0c0, 3047, 0x264308751a9bc⟩,
  ⟨0x3c3cccc33, 0xc018981c5cb91f0c0, 5092, 0x643210875a9cb⟩,
]

private theorem ok0180 : verifySharpSlice 4 9 0x2056d 26 18 9 []
    moves0180 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0180 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2056d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2056d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0180

private def moves0181 : List LeafMove := [
  ⟨0x169666ac9, 0x24060345656ad4d840, 5058, 0x6421398750acb⟩,
  ⟨0x169666a9c, 0x30048345656ad4d840, 5058, 0x6421398750abc⟩,
  ⟨0x169666a99, 0x24048345656ad4d840, 7490, 0x6410329875acb⟩,
  ⟨0x169666a95, 0x14048345656ad4d840, 5093, 0x6421098753abc⟩,
  ⟨0x169666a59, 0x24028345656ad4d840, 5093, 0x6421098753acb⟩,
  ⟨0x169666699, 0x240482c5656ad4d840, 5094, 0x6421098753acb⟩,
]

private theorem ok0181 : verifySharpSlice 4 9 0x956d 26 17 9 []
    moves0181 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0181 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x956d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0181

private def moves0182 : List LeafMove := [
  ⟨0x3c3ccccc3, 0xc260981c1cb91f0c0, 4534, 0x6432759ba810c⟩,
]

private theorem ok0182 : verifySharpSlice 4 9 0x82046d 26 18 9 []
    moves0182 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0182 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x82046d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x82046d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0182

private def moves0183 : List LeafMove := [
  ⟨0x169666ac9, 0x240e0344656ad4d840, 4656, 0x462187539ba0c⟩,
  ⟨0x169666aa9, 0x240d0344656ad4d840, 7586, 0x416875239ba0c⟩,
]

private theorem ok0183 : verifySharpSlice 4 9 0x20916d 26 17 9 []
    moves0183 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0183 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20916d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0183

private def moves0184 : List LeafMove := [
]

private theorem ok0184 : verifySharpSlice 4 9 0x20956d 26 16 9 []
    moves0184 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0184 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20956d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0184

private def moves0185 : List LeafMove := [
]

private theorem ok0185 : verifySharpSlice 4 9 0x4082044d 26 18 9 []
    moves0185 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0185 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4082044d) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4082044d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0185

private def moves0186 : List LeafMove := [
]

private theorem ok0186 : verifySharpSlice 4 9 0x1020912d 26 17 9 []
    moves0186 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0186 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020912d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020912d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0186

end IndependentCoreLight
