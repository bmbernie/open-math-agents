import IndependentCoreLeafReplay
import IndependentCoreTargets

namespace IndependentCoreLight

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves0433 : List LeafMove := [
  ⟨0x3c3c3ccc4, 0x410260394c83391f0c0, 2937, 0x2643859710bac⟩,
  ⟨0x3c3c3cc4c, 0x430220394c83391f0c0, 2937, 0x2843679510cab⟩,
  ⟨0x3c3c3c4cc, 0x430260294c83391f0c0, 2937, 0x2863497510cba⟩,
  ⟨0x3c3c34ccc, 0x430260394483391f0c0, 2707, 0x2486375109cba⟩,
  ⟨0x3c3c1cccc, 0x430260394c81391f0c0, 3053, 0x326489750cba1⟩,
  ⟨0x3c3c1ccc6, 0x418260394c81391f0c0, 2943, 0x2364859710bac⟩,
  ⟨0x3c343cccc, 0x430260394c83291f0c0, 2707, 0x2684395107cab⟩,
  ⟨0x3c1c3cccc, 0x430260394c83390f0c0, 3053, 0x328469570bca1⟩,
  ⟨0x3c1c3cc6c, 0x430230394c83390f0c0, 2943, 0x2384679510cab⟩,
  ⟨0x343c3cccc, 0x430260394c83391d0c0, 2707, 0x2864397105bac⟩,
  ⟨0x169696a66, 0x4182303546892d4d840, 2943, 0x1286497530cba⟩,
  ⟨0x169696666, 0x4182302d46892d4d840, 3053, 0x218647590acb3⟩,
]

private theorem ok0433 : verifySharpSlice 4 9 0x10080d20d 26 17 9 []
    moves0433 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0433 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x10080d20d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x10080d20d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0433

private def moves0438 : List LeafMove := [
  ⟨0x3c3cc3cc4, 0x81106039034cb91f0c0, 2969, 0x2643975810abc⟩,
  ⟨0x3c3cc3c4c, 0x83102039034cb91f0c0, 2969, 0x2643975810acb⟩,
  ⟨0x3c3cc34cc, 0x83106029034cb91f0c0, 2964, 0x2693487510cba⟩,
  ⟨0x3c3cc1ccc, 0x83106039014cb91f0c0, 3571, 0x32649875cb0a1⟩,
  ⟨0x3c3cc1cc6, 0x81906039014cb91f0c0, 2946, 0x2364975810abc⟩,
  ⟨0x3c3cc1c6c, 0x83103039014cb91f0c0, 2946, 0x2364975810acb⟩,
  ⟨0x3c3cc1c6a, 0x82903039014cb91f0c0, 2994, 0x432691758acb0⟩,
  ⟨0x3c3cc1c66, 0x81903039014cb91f0c0, 1669, 0x2461397580acb⟩,
  ⟨0x3c3c49c66, 0x819030390944b91f0c0, 1423, 0x264931750cb8a⟩,
  ⟨0x3c3c43ccc, 0x831060390344b91f0c0, 2708, 0x2469375108cba⟩,
  ⟨0x3c34c3ccc, 0x83106039034ca91f0c0, 2706, 0x269435810acb7⟩,
  ⟨0x3c1cc3ccc, 0x83106039034cb90f0c0, 3052, 0x324968750cba1⟩,
  ⟨0x3c1c69c66, 0x819030390946b90f0c0, 1644, 0x2941367580acb⟩,
  ⟨0x343cc3ccc, 0x83106039034cb91d0c0, 2706, 0x269437810acb5⟩,
  ⟨0x169669a66, 0x819030350946ad4d840, 2945, 0x1269487530cba⟩,
  ⟨0x169669666, 0x8190302d0946ad4d840, 3250, 0x21694758a0cb3⟩,
]

private theorem ok0438 : verifySharpSlice 4 9 0x20400c12d 26 17 9 []
    moves0438 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0438 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x20400c12d) 26 17) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x20400c12d profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0438

private def moves0442 : List LeafMove := [
]

private theorem ok0442 : verifySharpSlice 4 9 0x4108b 26 20 9 []
    moves0442 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0442 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x4108b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x4108b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0442

private def moves0443 : List LeafMove := [
]

private theorem ok0443 : verifySharpSlice 4 9 0x800108b 26 20 9 []
    moves0443 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0443 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x800108b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x800108b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0443

private def moves0444 : List LeafMove := [
  ⟨0x3cccc333d, 0x3441886231c38e70c0, 7681, 0x43207651ba9c8⟩,
  ⟨0x3cccc3337, 0x1c41886231c38e70c0, 10481, 0x42103765ba9c8⟩,
]

private theorem ok0444 : verifySharpSlice 4 9 0x102084b 26 19 9 []
    moves0444 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0444 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x102084b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x102084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0444

private def moves0445 : List LeafMove := [
]

private theorem ok0445 : verifySharpSlice 4 9 0x80010008b 26 20 9 []
    moves0445 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0445 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80010008b) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80010008b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0445

private def moves0446 : List LeafMove := [
]

private theorem ok0446 : verifySharpSlice 4 9 0x80002084b 26 19 9 []
    moves0446 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0446 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80002084b) 26 19) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80002084b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0446

private def moves0447 : List LeafMove := [
  ⟨0x3ccccc333, 0x20c218461c1c38e70c0, 7691, 0x43276510cba98⟩,
]

private theorem ok0447 : verifySharpSlice 4 9 0x8081044b 26 18 9 []
    moves0447 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0447 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x8081044b) 26 18) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x8081044b profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0447

private def moves0448 : List LeafMove := [
  ⟨0x3c3c3cc7b, 0x2c03a181c83991f0c0, 1409, 0x321084756a9cb⟩,
]

private theorem ok0448 : verifySharpSlice 4 9 0x80625 26 20 9 []
    moves0448 IndependentCoreTargets.table = true := by
  decide +kernel

theorem checked0448 (profiles : List ℕ)
    (generated : profiles ∈ sharpAssignments 4 (matrix 9 0x80625) 26 20) :
    ∃ target ∈ IndependentCoreTargets.words.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 0x80625 profiles)) order = matrix 13 target :=
  verifiedSharpSlice_relabel generated ok0448

end IndependentCoreLight
