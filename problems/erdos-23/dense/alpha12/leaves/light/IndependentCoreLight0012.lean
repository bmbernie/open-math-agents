import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0187 : List LeafMove := [
]

private theorem ok0187 : verifySharpSlice 4 9 0x1020916d 26 16 9 []
    moves0187 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0187 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1020916d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1020916d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0187

private def moves0188 : List LeafMove := [
]

private theorem ok0188 : verifySharpSlice 4 9 0x2956d 26 16 9 []
    moves0188 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0188 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2956d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0188

private def moves0189 : List LeafMove := [
]

private theorem ok0189 : verifySharpSlice 4 9 0x80956d 26 16 9 []
    moves0189 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0189 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80956d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80956d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0189

private def moves0190 : List LeafMove := [
]

private theorem ok0190 : verifySharpSlice 4 9 0x4080856d 26 16 9 []
    moves0190 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0190 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4080856d) 26 16) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4080856d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0190

private def moves0191 : List LeafMove := [
]

private theorem ok0191 : verifySharpSlice 4 9 0x2084b 26 20 9 []
    moves0191 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0191 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x2084b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x2084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0191

private def moves0192 : List LeafMove := [
]

private theorem ok0192 : verifySharpSlice 4 9 0x800084b 26 20 9 []
    moves0192 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0192 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800084b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0192

private def moves0193 : List LeafMove := [
  ⟨0x3ccccc337, 0x1c218461c1c38e70c0, 7653, 0x4231065bac987⟩,
]

private theorem ok0193 : verifySharpSlice 4 9 0x81044b 26 19 9 []
    moves0193 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0193 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x81044b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x81044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0193

private def moves0194 : List LeafMove := [
]

private theorem ok0194 : verifySharpSlice 4 9 0x80010004b 26 20 9 []
    moves0194 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0194 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80010004b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80010004b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0194

private def moves0195 : List LeafMove := [
]

private theorem ok0195 : verifySharpSlice 4 9 0x80001044b 26 19 9 []
    moves0195 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0195 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80001044b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80001044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0195

private def moves0196 : List LeafMove := [
  ⟨0x3cccccc33, 0x10c118381c1c38e70c0, 7358, 0x43265cb10a987⟩,
]

private theorem ok0196 : verifySharpSlice 4 9 0x4040844b 26 18 9 []
    moves0196 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0196 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4040844b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4040844b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0196

private def moves0197 : List LeafMove := [
]

private theorem ok0197 : verifySharpSlice 4 9 0x4ad 26 20 9 []
    moves0197 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0197 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4ad) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4ad profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0197

private def moves0198 : List LeafMove := [
]

private theorem ok0198 : verifySharpSlice 4 9 0x40465 26 20 9 []
    moves0198 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0198 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x40465) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x40465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0198

private def moves0199 : List LeafMove := [
  ⟨0x3cc3cc3d6, 0x18068461c1cc6e70c0, 6855, 0x42357061ab98c⟩,
  ⟨0x3cc3cc3d5, 0x14068461c1cc6e70c0, 7390, 0x4235076ab198c⟩,
  ⟨0x3cc3cc3d3, 0xc068461c1cc6e70c0, 7433, 0x43250761ab98c⟩,
  ⟨0x3cc3cc3c7, 0x1c060461c1cc6e70c0, 9139, 0x42537106ca98b⟩,
  ⟨0x3cc3cc37c, 0x30038461c1cc6e70c0, 9139, 0x42537106ba98c⟩,
  ⟨0x3cc3cc379, 0x24038461c1cc6e70c0, 7432, 0x42350761ab98c⟩,
  ⟨0x3cc3cc375, 0x14038461c1cc6e70c0, 10300, 0x42503716ba98c⟩,
  ⟨0x3cc3cc373, 0xc038461c1cc6e70c0, 10687, 0x42105736ab98c⟩,
  ⟨0x3cc3cc35e, 0x38028461c1cc6e70c0, 6855, 0x42357160ac98b⟩,
  ⟨0x3cc3cc35d, 0x34028461c1cc6e70c0, 7390, 0x4235076ac198b⟩,
  ⟨0x3cc3cc35b, 0x2c028461c1cc6e70c0, 7432, 0x43250761ac98b⟩,
  ⟨0x3cc3cc357, 0x1c028461c1cc6e70c0, 10300, 0x42503716ca98b⟩,
  ⟨0x3cc3cc33d, 0x34018461c1cc6e70c0, 7433, 0x43250761ac98b⟩,
  ⟨0x3cc3cc337, 0x1c018461c1cc6e70c0, 10687, 0x42105736ac98b⟩,
]

private theorem ok0199 : verifySharpSlice 4 9 0x10473 26 19 9 []
    moves0199 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0199 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10473) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10473 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0199

private def moves0200 : List LeafMove := [
]

private theorem ok0200 : verifySharpSlice 4 9 0x210400b 26 20 9 []
    moves0200 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0200 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x210400b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x210400b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0200

private def moves0201 : List LeafMove := [
  ⟨0x3c3cccc3d, 0x34118381c1c991f0c0, 6592, 0x324506a9871cb⟩,
  ⟨0x3c3cccc37, 0x1c118381c1c991f0c0, 9059, 0x4253610cb7a98⟩,
]

private theorem ok0201 : verifySharpSlice 4 9 0x408465 26 19 9 []
    moves0201 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0201 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x408465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x408465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0201

private def moves0202 : List LeafMove := [
  ⟨0x3c3cccc3d, 0x34418381c1c991f0c0, 2716, 0x4326750bc1a98⟩,
  ⟨0x3c3cccc37, 0x1c418381c1c991f0c0, 7375, 0x42310657cba98⟩,
]

private theorem ok0202 : verifySharpSlice 4 9 0x1008465 26 19 9 []
    moves0202 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0202 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x1008465) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x1008465 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0202

end IndependentCoreLight
