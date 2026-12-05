import Erdos23SparseRows

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private theorem value6_0 : groupedScoreExec [group0] (matrix 5 0x4b) = (14972546127052800000000000 : ℤ) := by
  decide +kernel

private theorem value6_1 : groupedScoreExec [group1] (matrix 5 0x4b) = (0 : ℤ) := by
  decide +kernel

private theorem value6_2 : groupedScoreExec [group2] (matrix 5 0x4b) = (0 : ℤ) := by
  decide +kernel

private theorem value6_3 : groupedScoreExec [group3] (matrix 5 0x4b) = (-4947122058604092027657216 : ℤ) := by
  decide +kernel

private theorem value6_4 : groupedScoreExec [group4] (matrix 5 0x4b) = (-23180888969291559876936192 : ℤ) := by
  decide +kernel

private theorem value6_5 : groupedScoreExec [group5] (matrix 5 0x4b) = (12934399208538944491153920 : ℤ) := by
  decide +kernel

theorem host6 : groupedScoreExec groups (matrix 5 0x4b) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x4b) +
      groupedScoreExec [group1] (matrix 5 0x4b) +
      groupedScoreExec [group2] (matrix 5 0x4b) +
      groupedScoreExec [group3] (matrix 5 0x4b) +
      groupedScoreExec [group4] (matrix 5 0x4b) +
      groupedScoreExec [group5] (matrix 5 0x4b) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221065692303907413439488 : ℤ) := by
      rw [value6_0, value6_1, value6_2, value6_3, value6_4, value6_5]; decide
    _ < 0 := by decide

private theorem value7_0 : groupedScoreExec [group0] (matrix 5 0x8b) = (-13761467171020800000000000 : ℤ) := by
  decide +kernel

private theorem value7_1 : groupedScoreExec [group1] (matrix 5 0x8b) = (-6659815002469852590385920 : ℤ) := by
  decide +kernel

private theorem value7_2 : groupedScoreExec [group2] (matrix 5 0x8b) = (-369653900336880423618816 : ℤ) := by
  decide +kernel

private theorem value7_3 : groupedScoreExec [group3] (matrix 5 0x8b) = (2982348406030766902981632 : ℤ) := by
  decide +kernel

private theorem value7_4 : groupedScoreExec [group4] (matrix 5 0x8b) = (25363328950201547339920512 : ℤ) := by
  decide +kernel

private theorem value7_5 : groupedScoreExec [group5] (matrix 5 0x8b) = (-7776058103702161272700800 : ℤ) := by
  decide +kernel

theorem host7 : groupedScoreExec groups (matrix 5 0x8b) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x8b) +
      groupedScoreExec [group1] (matrix 5 0x8b) +
      groupedScoreExec [group2] (matrix 5 0x8b) +
      groupedScoreExec [group3] (matrix 5 0x8b) +
      groupedScoreExec [group4] (matrix 5 0x8b) +
      groupedScoreExec [group5] (matrix 5 0x8b) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221316821297380043803392 : ℤ) := by
      rw [value7_0, value7_1, value7_2, value7_3, value7_4, value7_5]; decide
    _ < 0 := by decide

end CheckFlagCertificate61To79
