import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves073 : List LeafMove := [
  ⟨0x7e07e198fe, 0xf8118327887f038000, 4794, 0xc6701543892ab⟩,
  ⟨0x7e07e198fd, 0xf4118327887f038000, 12019, 0x60c784359b1a2⟩,
  ⟨0x7e07e198ef, 0xbc118327887f038000, 9775, 0x7c6915384a2b⟩,
  ⟨0x7e07e198df, 0x7c118327887f038000, 9776, 0x7c6914385b2a⟩,
]

private theorem ok073 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 35]
      moves073 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node073 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 35] :=
  nodeCovered_of_slice ok073

private def moves074 : List LeafMove := [
  ⟨0x7e07e197ea, 0xa80f8327887f038000, 9773, 0x36b7840195c2a⟩,
  ⟨0x7e07e197e6, 0x980f8327887f038000, 8275, 0x7b69210438c5a⟩,
  ⟨0x7e07e197e3, 0x8c0f8327887f038000, 9776, 0x7b6914385c2a⟩,
]

private theorem ok074 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 31]
      moves074 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node074 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 31] :=
  nodeCovered_of_slice ok074

private def moves075 : List LeafMove := [
  ⟨0x7e07e197ba, 0xe80f0327887f038000, 5936, 0x64378bc91a052⟩,
  ⟨0x7e07e197b9, 0xe40f0327887f038000, 5865, 0x6437b8c90a521⟩,
  ⟨0x7e07e197ae, 0xb80f0327887f038000, 8525, 0x63784c9b21a05⟩,
  ⟨0x7e07e197ab, 0xac0f0327887f038000, 12934, 0x736940bc81a52⟩,
  ⟨0x7e07e197a7, 0x9c0f0327887f038000, 11695, 0x769c043b218a5⟩,
  ⟨0x7e07e1978f, 0x3c0f0327887f038000, 11450, 0x6738cb92140a5⟩,
]

private theorem ok075 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 30]
      moves075 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node075 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 30] :=
  nodeCovered_of_slice ok075

private def moves076 : List LeafMove := [
  ⟨0x7e07e196fc, 0xf00d8327887f038000, 5866, 0x6437c8b90a521⟩,
  ⟨0x7e07e196ee, 0xb80d8327887f038000, 11669, 0x673c8940b1a52⟩,
  ⟨0x7e07e196ed, 0xb40d8327887f038000, 9684, 0x63078c4b95a12⟩,
  ⟨0x7e07e196e7, 0x9c0d8327887f038000, 11761, 0x760c9843b1a25⟩,
]

private theorem ok076 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 27]
      moves076 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node076 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 27] :=
  nodeCovered_of_slice ok076

private def moves077 : List LeafMove := [
  ⟨0x7e07e196af, 0xbc0d0327887f038000, 11418, 0xc3674810952ba⟩,
]

private theorem ok077 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 26]
      moves077 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node077 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 26] :=
  nodeCovered_of_slice ok077

private def moves078 : List LeafMove := [
]

private theorem ok078 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 25]
      moves078 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node078 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 25] :=
  nodeCovered_of_slice ok078

private def moves079 : List LeafMove := [
  ⟨0x7e07e193fa, 0xe8078327887f038000, 12935, 0x736940cb81a52⟩,
  ⟨0x7e07e193f9, 0xe4078327887f038000, 9683, 0x63078b4c95a21⟩,
  ⟨0x7e07e193f6, 0xd8078327887f038000, 11694, 0x76c903421b8a5⟩,
  ⟨0x7e07e193f3, 0xcc078327887f038000, 9365, 0x706943bc81a52⟩,
  ⟨0x7e07e193ee, 0xb8078327887f038000, 12270, 0x7369c0b218a45⟩,
  ⟨0x7e07e193eb, 0xac078327887f038000, 9962, 0x70369cb81a425⟩,
  ⟨0x7e07e193e7, 0x9c078327887f038000, 8912, 0x7069c3b218a45⟩,
  ⟨0x7e07e193de, 0x78078327887f038000, 11450, 0x6738bc92140a5⟩,
  ⟨0x7e07e193d7, 0x5c078327887f038000, 11038, 0x7609cb21843a5⟩,
]

private theorem ok079 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 15]
      moves079 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node079 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 15] :=
  nodeCovered_of_slice ok079

private def moves080 : List LeafMove := [
  ⟨0x7e07e193be, 0xf8070327887f038000, 9776, 0x36c7842190a5b⟩,
  ⟨0x7e07e193bb, 0xec070327887f038000, 9775, 0x36c7840192b5a⟩,
  ⟨0x7e07e193b7, 0xdc070327887f038000, 4794, 0xc7634021985ba⟩,
  ⟨0x7e07e193af, 0xbc070327887f038000, 12019, 0x73c692108a4b5⟩,
]

private theorem ok080 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 14]
      moves080 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node080 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 14] :=
  nodeCovered_of_slice ok080

private def moves081 : List LeafMove := [
  ⟨0x7e07e192fe, 0xf8058327887f038000, 11422, 0xc3760914825ba⟩,
  ⟨0x7e07e192f7, 0xdc058327887f038000, 11422, 0xc0673841952ab⟩,
]

private theorem ok081 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 11]
      moves081 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node081 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 11] :=
  nodeCovered_of_slice ok081

private def moves082 : List LeafMove := [
  ⟨0x7e07e191fe, 0xf8038327887f038000, 4793, 0xc7602143985ba⟩,
  ⟨0x7e07e191fb, 0xec038327887f038000, 9774, 0x7c6914382b5a⟩,
  ⟨0x7e07e191ef, 0xbc038327887f038000, 5945, 0x70c692138a4b5⟩,
]

private theorem ok082 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 25, 7]
      moves082 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node082 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 25, 7] :=
  nodeCovered_of_slice ok082

end IndependentCoreHeavy0004
