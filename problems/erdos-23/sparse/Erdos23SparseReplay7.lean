import Erdos23SparseRows

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private theorem value12_0 : groupedScoreExec [group0] (matrix 5 0x73) = (-23315172353510400000000000 : ℤ) := by
  decide +kernel

private theorem value12_1 : groupedScoreExec [group1] (matrix 5 0x73) = (22166745434519132177938944 : ℤ) := by
  decide +kernel

private theorem value12_2 : groupedScoreExec [group2] (matrix 5 0x73) = (-422461600385006198421504 : ℤ) := by
  decide +kernel

private theorem value12_3 : groupedScoreExec [group3] (matrix 5 0x73) = (8905951869254048063537280 : ℤ) := by
  decide +kernel

private theorem value12_4 : groupedScoreExec [group4] (matrix 5 0x73) = (-2207470338694693871517312 : ℤ) := by
  decide +kernel

private theorem value12_5 : groupedScoreExec [group5] (matrix 5 0x73) = (-5348151513588104097026304 : ℤ) := by
  decide +kernel

theorem host12 : groupedScoreExec groups (matrix 5 0x73) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x73) +
      groupedScoreExec [group1] (matrix 5 0x73) +
      groupedScoreExec [group2] (matrix 5 0x73) +
      groupedScoreExec [group3] (matrix 5 0x73) +
      groupedScoreExec [group4] (matrix 5 0x73) +
      groupedScoreExec [group5] (matrix 5 0x73) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-220558502405023925488896 : ℤ) := by
      rw [value12_0, value12_1, value12_2, value12_3, value12_4, value12_5]; decide
    _ < 0 := by decide

private theorem value13_0 : groupedScoreExec [group0] (matrix 5 0x1b3) = (-15276654954823680000000000 : ℤ) := by
  decide +kernel

private theorem value13_1 : groupedScoreExec [group1] (matrix 5 0x1b3) = (0 : ℤ) := by
  decide +kernel

private theorem value13_2 : groupedScoreExec [group2] (matrix 5 0x1b3) = (0 : ℤ) := by
  decide +kernel

private theorem value13_3 : groupedScoreExec [group3] (matrix 5 0x1b3) = (-2661092704961841096669888 : ℤ) := by
  decide +kernel

private theorem value13_4 : groupedScoreExec [group4] (matrix 5 0x1b3) = (-499792118669032219012224 : ℤ) := by
  decide +kernel

private theorem value13_5 : groupedScoreExec [group5] (matrix 5 0x1b3) = (18216919399433512904372160 : ℤ) := by
  decide +kernel

theorem host13 : groupedScoreExec groups (matrix 5 0x1b3) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x1b3) +
      groupedScoreExec [group1] (matrix 5 0x1b3) +
      groupedScoreExec [group2] (matrix 5 0x1b3) +
      groupedScoreExec [group3] (matrix 5 0x1b3) +
      groupedScoreExec [group4] (matrix 5 0x1b3) +
      groupedScoreExec [group5] (matrix 5 0x1b3) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-220620379021040411309952 : ℤ) := by
      rw [value13_0, value13_1, value13_2, value13_3, value13_4, value13_5]; decide
    _ < 0 := by decide

end CheckFlagCertificate61To79
