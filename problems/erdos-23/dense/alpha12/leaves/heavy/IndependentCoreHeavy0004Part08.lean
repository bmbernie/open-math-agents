import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0004

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves096 : List LeafMove := [
  ⟨0x7e07e0bf78, 0xe01e8167887f038000, 5945, 0x63b785409a1c2⟩,
  ⟨0x7e07e0bf74, 0xd01e8167887f038000, 8274, 0x6b78354029a1c⟩,
  ⟨0x7e07e0bf72, 0xc81e8167887f038000, 4794, 0xb6710354892ca⟩,
  ⟨0x7e07e0bf71, 0xc41e8167887f038000, 12019, 0x60b785439a1c2⟩,
  ⟨0x7e07e0bf5c, 0x701e8167887f038000, 9775, 0x36b7842091a5c⟩,
  ⟨0x7e07e0bf5a, 0x681e8167887f038000, 11422, 0xb3761904825ac⟩,
  ⟨0x7e07e0bf56, 0x581e8167887f038000, 4792, 0xb7612043985ca⟩,
  ⟨0x7e07e0bf55, 0x541e8167887f038000, 9773, 0x7b6924381a5c⟩,
  ⟨0x7e07e0bf53, 0x4c1e8167887f038000, 11418, 0xb0761943825ca⟩,
  ⟨0x7e07e0bf4e, 0x381e8167887f038000, 11388, 0xb37691208ca54⟩,
  ⟨0x7e07e0bf47, 0x1c1e8167887f038000, 8555, 0xb70691328ca54⟩,
]

private theorem ok096 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 61]
      moves096 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node096 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 61] :=
  nodeCovered_of_slice ok096

private def moves097 : List LeafMove := [
  ⟨0x7e07e0bf3c, 0xf01e0167887f038000, 7962, 0x6378cb5492a10⟩,
  ⟨0x7e07e0bf39, 0xe41e0167887f038000, 8912, 0x6378b0c549a12⟩,
  ⟨0x7e07e0bf35, 0xd41e0167887f038000, 11852, 0x67830bc5492a1⟩,
  ⟨0x7e07e0bf33, 0xcc1e0167887f038000, 11695, 0x678b310c549a2⟩,
  ⟨0x7e07e0bf1d, 0x741e0167887f038000, 9304, 0x63780b9c42a15⟩,
  ⟨0x7e07e0bf1b, 0x6c1e0167887f038000, 11761, 0x673b8910c4a52⟩,
  ⟨0x7e07e0bf17, 0x5c1e0167887f038000, 11339, 0x7610b93c284a5⟩,
  ⟨0x7e07e0bf0f, 0x3c1e0167887f038000, 12266, 0x736b910c28a54⟩,
]

private theorem ok097 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 60]
      moves097 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node097 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 60] :=
  nodeCovered_of_slice ok097

private def moves098 : List LeafMove := [
  ⟨0x7e07e0bef4, 0xd01d8167887f038000, 8275, 0x6b78543109c2a⟩,
  ⟨0x7e07e0bedc, 0x701d8167887f038000, 9776, 0x36b7841092c5a⟩,
  ⟨0x7e07e0bed5, 0x541d8167887f038000, 9773, 0x7b6913482c5a⟩,
]

private theorem ok098 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 59]
      moves098 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node098 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 59] :=
  nodeCovered_of_slice ok098

private def moves099 : List LeafMove := [
  ⟨0x7e07e0be7c, 0xf01c8167887f038000, 8912, 0x6378c0b549a12⟩,
  ⟨0x7e07e0be7a, 0xe81c8167887f038000, 11038, 0x6738cb54910a2⟩,
  ⟨0x7e07e0be76, 0xd81c8167887f038000, 11694, 0x67c830154b9a2⟩,
  ⟨0x7e07e0be75, 0xd41c8167887f038000, 12270, 0x6078c3b549a12⟩,
  ⟨0x7e07e0be73, 0xcc1c8167887f038000, 11450, 0x7609bc85413a2⟩,
  ⟨0x7e07e0be5e, 0x781c8167887f038000, 9365, 0x637810bc94a25⟩,
  ⟨0x7e07e0be5d, 0x741c8167887f038000, 9962, 0x63078cb94a152⟩,
  ⟨0x7e07e0be57, 0x5c1c8167887f038000, 12935, 0x607813cb94a25⟩,
  ⟨0x7e07e0be4f, 0x3c1c8167887f038000, 9683, 0x70369b1c82a54⟩,
]

private theorem ok099 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 57]
      moves099 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node099 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 57] :=
  nodeCovered_of_slice ok099

private def moves100 : List LeafMove := [
  ⟨0x7e07e0be3d, 0xf41c0167887f038000, 5945, 0x63c785409a1b2⟩,
  ⟨0x7e07e0be37, 0xdc1c0167887f038000, 4793, 0xc6735410892ba⟩,
  ⟨0x7e07e0be1f, 0x7c1c0167887f038000, 9774, 0x36c7841095b2a⟩,
]

private theorem ok100 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 56]
      moves100 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node100 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 56] :=
  nodeCovered_of_slice ok100

private def moves101 : List LeafMove := [
  ⟨0x7e07e0bdf8, 0xe01b8167887f038000, 4793, 0xb6735410892ca⟩,
  ⟨0x7e07e0bdf4, 0xd01b8167887f038000, 8275, 0x7b69102548a3c⟩,
  ⟨0x7e07e0bdf1, 0xc41b8167887f038000, 9776, 0x7b6915483a2c⟩,
  ⟨0x7e07e0bddc, 0x701b8167887f038000, 4794, 0xb7634210985ac⟩,
  ⟨0x7e07e0bdd9, 0x641b8167887f038000, 11422, 0xb0673841952ca⟩,
  ⟨0x7e07e0bdd5, 0x541b8167887f038000, 5946, 0x70b691248a3c5⟩,
  ⟨0x7e07e0bdcd, 0x341b8167887f038000, 8556, 0xb70693218ca54⟩,
]

private theorem ok101 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 55]
      moves101 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node101 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 55] :=
  nodeCovered_of_slice ok101

private def moves102 : List LeafMove := [
  ⟨0x7e07e0bd7c, 0xf01a8167887f038000, 11852, 0x67830cb5492a1⟩,
  ⟨0x7e07e0bd7a, 0xe81a8167887f038000, 11694, 0x67b831054c9a2⟩,
  ⟨0x7e07e0bd79, 0xe41a8167887f038000, 12270, 0x6078b3c549a12⟩,
  ⟨0x7e07e0bd76, 0xd81a8167887f038000, 11044, 0x76910cb2854a3⟩,
  ⟨0x7e07e0bd75, 0xd41a8167887f038000, 11903, 0x76098254cba13⟩,
  ⟨0x7e07e0bd73, 0xcc1a8167887f038000, 8525, 0x70691b8c54a32⟩,
  ⟨0x7e07e0bd5e, 0x781a8167887f038000, 11336, 0x76b10932c84a5⟩,
  ⟨0x7e07e0bd5d, 0x741a8167887f038000, 12714, 0x60783b9c42a15⟩,
  ⟨0x7e07e0bd5b, 0x6c1a8167887f038000, 11669, 0x760b9813c4a25⟩,
  ⟨0x7e07e0bd57, 0x5c1a8167887f038000, 7958, 0x7069b1c284a35⟩,
  ⟨0x7e07e0bd4f, 0x3c1a8167887f038000, 8463, 0x7069b132c8a54⟩,
]

private theorem ok102 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 53]
      moves102 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node102 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 53] :=
  nodeCovered_of_slice ok102

private def moves103 : List LeafMove := [
  ⟨0x7e07e0bd3d, 0xf41a0167887f038000, 8274, 0x6c78354029a1b⟩,
  ⟨0x7e07e0bd3b, 0xec1a0167887f038000, 8275, 0x6c78543109b2a⟩,
  ⟨0x7e07e0bd37, 0xdc1a0167887f038000, 8275, 0x7c69102548a3b⟩,
  ⟨0x7e07e0bd1f, 0x7c1a0167887f038000, 8274, 0x7c69210438b5a⟩,
]

private theorem ok103 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 52]
      moves103 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node103 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 52] :=
  nodeCovered_of_slice ok103

private def moves104 : List LeafMove := [
  ⟨0x7e07e0bcfc, 0xf0198167887f038000, 11695, 0x678c310b549a2⟩,
  ⟨0x7e07e0bcf9, 0xe4198167887f038000, 11450, 0x7609cb85413a2⟩,
  ⟨0x7e07e0bcf5, 0xd4198167887f038000, 8525, 0x70691c8b54a32⟩,
  ⟨0x7e07e0bcdd, 0x74198167887f038000, 12934, 0x607813bc94a25⟩,
  ⟨0x7e07e0bcd7, 0x5c198167887f038000, 5936, 0x71069bc84a325⟩,
  ⟨0x7e07e0bccf, 0x3c198167887f038000, 5865, 0x7106b9c83a254⟩,
]

private theorem ok104 :
    verifySharpSliceList 6 7 0xd 26 23 1 [7, 56, 7, 56, 11, 51]
      moves104 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node104 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0xd, 23⟩ 1 [7, 56, 7, 56, 11, 51] :=
  nodeCovered_of_slice ok104

end IndependentCoreHeavy0004
