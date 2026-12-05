import Erdos23SparseRows

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private theorem value8_0 : groupedScoreExec [group0] (matrix 5 0x13) = (-982546056391680000000000 : ℤ) := by
  decide +kernel

private theorem value8_1 : groupedScoreExec [group1] (matrix 5 0x13) = (-15434324128525799555688960 : ℤ) := by
  decide +kernel

private theorem value8_2 : groupedScoreExec [group2] (matrix 5 0x13) = (844923200770012396843008 : ℤ) := by
  decide +kernel

private theorem value8_3 : groupedScoreExec [group3] (matrix 5 0x13) = (-7325614287627172967282688 : ℤ) := by
  decide +kernel

private theorem value8_4 : groupedScoreExec [group4] (matrix 5 0x13) = (21290096395611052828144128 : ℤ) := by
  decide +kernel

private theorem value8_5 : groupedScoreExec [group5] (matrix 5 0x13) = (1386225670093251036162432 : ℤ) := by
  decide +kernel

theorem host8 : groupedScoreExec groups (matrix 5 0x13) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x13) +
      groupedScoreExec [group1] (matrix 5 0x13) +
      groupedScoreExec [group2] (matrix 5 0x13) +
      groupedScoreExec [group3] (matrix 5 0x13) +
      groupedScoreExec [group4] (matrix 5 0x13) +
      groupedScoreExec [group5] (matrix 5 0x13) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221239206070336261822080 : ℤ) := by
      rw [value8_0, value8_1, value8_2, value8_3, value8_4, value8_5]; decide
    _ < 0 := by decide

private theorem value9_0 : groupedScoreExec [group0] (matrix 5 0x113) = (-18614012197017600000000000 : ℤ) := by
  decide +kernel

private theorem value9_1 : groupedScoreExec [group1] (matrix 5 0x113) = (18511970206835183361136128 : ℤ) := by
  decide +kernel

private theorem value9_2 : groupedScoreExec [group2] (matrix 5 0x113) = (-2006692601828779442502144 : ℤ) := by
  decide +kernel

private theorem value9_3 : groupedScoreExec [group3] (matrix 5 0x113) = (-590637574163537072460288 : ℤ) := by
  decide +kernel

private theorem value9_4 : groupedScoreExec [group4] (matrix 5 0x113) = (-2858718385936539422144640 : ℤ) := by
  decide +kernel

private theorem value9_5 : groupedScoreExec [group5] (matrix 5 0x113) = (5337240452554911868241472 : ℤ) := by
  decide +kernel

theorem host9 : groupedScoreExec groups (matrix 5 0x113) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x113) +
      groupedScoreExec [group1] (matrix 5 0x113) +
      groupedScoreExec [group2] (matrix 5 0x113) +
      groupedScoreExec [group3] (matrix 5 0x113) +
      groupedScoreExec [group4] (matrix 5 0x113) +
      groupedScoreExec [group5] (matrix 5 0x113) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-220850099556360707729472 : ℤ) := by
      rw [value9_0, value9_1, value9_2, value9_3, value9_4, value9_5]; decide
    _ < 0 := by decide

end CheckFlagCertificate61To79
