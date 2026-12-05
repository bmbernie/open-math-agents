import Erdos23SparseRows

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private theorem value0_0 : groupedScoreExec [group0] (matrix 5 0x0) = (0 : ℤ) := by
  decide +kernel

private theorem value0_1 : groupedScoreExec [group1] (matrix 5 0x0) = (0 : ℤ) := by
  decide +kernel

private theorem value0_2 : groupedScoreExec [group2] (matrix 5 0x0) = (0 : ℤ) := by
  decide +kernel

private theorem value0_3 : groupedScoreExec [group3] (matrix 5 0x0) = (0 : ℤ) := by
  decide +kernel

private theorem value0_4 : groupedScoreExec [group4] (matrix 5 0x0) = (-7291491300647835471463680 : ℤ) := by
  decide +kernel

private theorem value0_5 : groupedScoreExec [group5] (matrix 5 0x0) = (7070379436070213344266240 : ℤ) := by
  decide +kernel

theorem host0 : groupedScoreExec groups (matrix 5 0x0) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x0) +
      groupedScoreExec [group1] (matrix 5 0x0) +
      groupedScoreExec [group2] (matrix 5 0x0) +
      groupedScoreExec [group3] (matrix 5 0x0) +
      groupedScoreExec [group4] (matrix 5 0x0) +
      groupedScoreExec [group5] (matrix 5 0x0) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221111864577622127197440 : ℤ) := by
      rw [value0_0, value0_1, value0_2, value0_3, value0_4, value0_5]; decide
    _ < 0 := by decide

private theorem value1_0 : groupedScoreExec [group0] (matrix 5 0x1) = (5898187529118720000000000 : ℤ) := by
  decide +kernel

private theorem value1_1 : groupedScoreExec [group1] (matrix 5 0x1) = (-3171534400235520000000000 : ℤ) := by
  decide +kernel

private theorem value1_2 : groupedScoreExec [group2] (matrix 5 0x1) = (158423100144377324408064 : ℤ) := by
  decide +kernel

private theorem value1_3 : groupedScoreExec [group3] (matrix 5 0x1) = (0 : ℤ) := by
  decide +kernel

private theorem value1_4 : groupedScoreExec [group4] (matrix 5 0x1) = (-252576879486288012868608 : ℤ) := by
  decide +kernel

private theorem value1_5 : groupedScoreExec [group5] (matrix 5 0x1) = (-2853975879385503927740928 : ℤ) := by
  decide +kernel

theorem host1 : groupedScoreExec groups (matrix 5 0x1) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x1) +
      groupedScoreExec [group1] (matrix 5 0x1) +
      groupedScoreExec [group2] (matrix 5 0x1) +
      groupedScoreExec [group3] (matrix 5 0x1) +
      groupedScoreExec [group4] (matrix 5 0x1) +
      groupedScoreExec [group5] (matrix 5 0x1) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221476529844214616201472 : ℤ) := by
      rw [value1_0, value1_1, value1_2, value1_3, value1_4, value1_5]; decide
    _ < 0 := by decide

end CheckFlagCertificate61To79
