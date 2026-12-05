import IndependentCoreSeedCoverage
import IndependentCoreTargets

namespace IndependentCoreHeavy0015

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def moves001 : List LeafMove := [
  ⟨0x7e381f8623, 0x8c2c0f18778f038000, 10031, 0x6987543acb102⟩,
  ⟨0x7e381f8607, 0x1c2c0f18778f038000, 10226, 0x698743ac5b210⟩,
  ⟨0x7e381d8e23, 0x8c3c0b18778f038000, 10031, 0x6987543bca102⟩,
  ⟨0x7e381d8e07, 0x1c3c0b18778f038000, 10226, 0x698743bc5a210⟩,
  ⟨0x7e380f8e07, 0x1c3c0f18378f038000, 12620, 0x6875439bac102⟩,
  ⟨0x7e181f8e23, 0x8c3c0f18758f038000, 8797, 0x697543ba8c102⟩,
  ⟨0x7e181f8e0b, 0x2c3c0f18758f038000, 6862, 0x69374ba8c5102⟩,
  ⟨0x7e181f8e07, 0x1c3c0f18758f038000, 9145, 0x69743ba85c210⟩,
  ⟨0x76381f8e23, 0x8c3c0f18778b038000, 8797, 0x698543ba7c102⟩,
  ⟨0x76381f8e0b, 0x2c3c0f18778b038000, 6862, 0x69384ba7c5102⟩,
  ⟨0x76381f8e07, 0x1c3c0f18778b038000, 9145, 0x69843ba75c210⟩,
]

private theorem ok001 :
    verifySharpSliceList 6 7 0x473 26 20 6 [7]
      moves001 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node001 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 6 [7] :=
  nodeCovered_of_slice ok001

private def moves007 : List LeafMove := [
  ⟨0x371c8ecd38, 0xe03a0d9a35cb818000, 9879, 0x69872435bac10⟩,
  ⟨0x371c8ecd34, 0xd03a0d9a35cb818000, 7240, 0x6928745ab3c10⟩,
  ⟨0x371c8ecd31, 0xc43a0d9a35cb818000, 10053, 0x6987245ba3c01⟩,
  ⟨0x371c8ecd2c, 0xb03a0d9a35cb818000, 7240, 0x6928735ba4c10⟩,
  ⟨0x371c8ecd29, 0xa43a0d9a35cb818000, 10053, 0x6987235ab4c01⟩,
  ⟨0x371c8ecd25, 0x943a0d9a35cb818000, 7419, 0x629875ba43c01⟩,
  ⟨0x371c8ecd23, 0x8c3a0d9a35cb818000, 10285, 0x698725ba43c10⟩,
  ⟨0x371c8ecd1c, 0x703a0d9a35cb818000, 7216, 0x6928743bac510⟩,
  ⟨0x371c8ecd19, 0x643a0d9a35cb818000, 10044, 0x6987243bac501⟩,
  ⟨0x371c8ecd15, 0x543a0d9a35cb818000, 7415, 0x692874ab35c01⟩,
  ⟨0x371c8ecd13, 0x4c3a0d9a35cb818000, 10274, 0x698724ba3c510⟩,
  ⟨0x371c8ecd0d, 0x343a0d9a35cb818000, 7415, 0x692873ba45c01⟩,
  ⟨0x371c8ecd0b, 0x2c3a0d9a35cb818000, 10274, 0x698723ab4c510⟩,
  ⟨0x371c8ecd07, 0x1c3a0d9a35cb818000, 7644, 0x69287bac43510⟩,
]

private theorem ok007 :
    verifySharpSliceList 6 7 0x473 26 20 1 [3, 28, 28, 35, 44, 52]
      moves007 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node007 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 1 [3, 28, 28, 35, 44, 52] :=
  nodeCovered_of_slice ok007

private def moves008 : List LeafMove := [
  ⟨0x371c8ecb34, 0xd0360d9a35cb818000, 7241, 0x6928735ba4c10⟩,
  ⟨0x371c8ecb31, 0xc4360d9a35cb818000, 10054, 0x6987325ba4c01⟩,
  ⟨0x371c8ecb25, 0x94360d9a35cb818000, 7254, 0x6928735bac041⟩,
  ⟨0x371c8ecb23, 0x8c360d9a35cb818000, 10088, 0x6987325bac104⟩,
  ⟨0x371c8ecb1c, 0x70360d9a35cb818000, 4751, 0x693287ba4c510⟩,
  ⟨0x371c8ecb15, 0x54360d9a35cb818000, 7418, 0x629873ba45c01⟩,
  ⟨0x371c8ecb13, 0x4c360d9a35cb818000, 10275, 0x698732ba4c510⟩,
  ⟨0x371c8ecb0d, 0x34360d9a35cb818000, 4798, 0x632987ba5c041⟩,
  ⟨0x371c8ecb07, 0x1c360d9a35cb818000, 7443, 0x629873ba5c104⟩,
]

private theorem ok008 :
    verifySharpSliceList 6 7 0x473 26 20 1 [3, 28, 28, 35, 44, 44]
      moves008 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node008 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 1 [3, 28, 28, 35, 44, 44] :=
  nodeCovered_of_slice ok008

private def moves009 : List LeafMove := [
  ⟨0x371c8ec734, 0xd02e0d9a35cb818000, 7217, 0x6928734bac510⟩,
  ⟨0x371c8ec731, 0xc42e0d9a35cb818000, 10047, 0x6987324abc501⟩,
  ⟨0x371c8ec72c, 0xb02e0d9a35cb818000, 4752, 0x693287ba4c510⟩,
  ⟨0x371c8ec725, 0x942e0d9a35cb818000, 7414, 0x692873ab4c501⟩,
  ⟨0x371c8ec723, 0x8c2e0d9a35cb818000, 10276, 0x698732ba4c510⟩,
  ⟨0x371c8ec715, 0x542e0d9a35cb818000, 7251, 0x6928734bac051⟩,
  ⟨0x371c8ec713, 0x4c2e0d9a35cb818000, 10081, 0x6987324bac105⟩,
  ⟨0x371c8ec70d, 0x342e0d9a35cb818000, 4797, 0x632987ba4c051⟩,
  ⟨0x371c8ec707, 0x1c2e0d9a35cb818000, 7435, 0x692873ab4c105⟩,
]

private theorem ok009 :
    verifySharpSliceList 6 7 0x473 26 20 1 [3, 28, 28, 35, 44, 28]
      moves009 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node009 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 1 [3, 28, 28, 35, 44, 28] :=
  nodeCovered_of_slice ok009

private def moves010 : List LeafMove := [
  ⟨0x371c8dcb34, 0xd0360b9a35cb818000, 7217, 0x6928734abc510⟩,
  ⟨0x371c8dcb31, 0xc4360b9a35cb818000, 10047, 0x6987324bac501⟩,
  ⟨0x371c8dcb2c, 0xb0360b9a35cb818000, 4752, 0x693287ab4c510⟩,
  ⟨0x371c8dcb25, 0x94360b9a35cb818000, 7414, 0x692873ba4c501⟩,
  ⟨0x371c8dcb23, 0x8c360b9a35cb818000, 10276, 0x698732ab4c510⟩,
  ⟨0x371c8dcb15, 0x54360b9a35cb818000, 7251, 0x6928734abc051⟩,
  ⟨0x371c8dcb13, 0x4c360b9a35cb818000, 10081, 0x6987324abc105⟩,
  ⟨0x371c8dcb0d, 0x34360b9a35cb818000, 4797, 0x632987ab4c051⟩,
  ⟨0x371c8dcb07, 0x1c360b9a35cb818000, 7435, 0x692873ba4c105⟩,
  ⟨0x371c8dc725, 0x942e0b9a35cb818000, 7252, 0x6928743bac051⟩,
  ⟨0x371c8dc723, 0x8c2e0b9a35cb818000, 10082, 0x6987432bac105⟩,
  ⟨0x371c8dc707, 0x1c2e0b9a35cb818000, 7255, 0x6928743bac105⟩,
]

private theorem ok010 :
    verifySharpSliceList 6 7 0x473 26 20 2 [3, 28, 28, 35, 28]
      moves010 IndependentCoreTargets.table = true := by
  decide +kernel

theorem node010 :
    NodeCovered 6 7 IndependentCoreTargets.table ⟨26, 0x473, 20⟩ 2 [3, 28, 28, 35, 28] :=
  nodeCovered_of_slice ok010

end IndependentCoreHeavy0015
