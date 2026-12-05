import Erdos23SparseRows

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private theorem value2_0 : groupedScoreExec [group0] (matrix 5 0x21) = (5507129367336960000000000 : ℤ) := by
  decide +kernel

private theorem value2_1 : groupedScoreExec [group1] (matrix 5 0x21) = (21249502581542400000000000 : ℤ) := by
  decide +kernel

private theorem value2_2 : groupedScoreExec [group2] (matrix 5 0x21) = (-2006692601828779442502144 : ℤ) := by
  decide +kernel

private theorem value2_3 : groupedScoreExec [group3] (matrix 5 0x21) = (0 : ℤ) := by
  decide +kernel

private theorem value2_4 : groupedScoreExec [group4] (matrix 5 0x21) = (-12973147269916696248190464 : ℤ) := by
  decide +kernel

private theorem value2_5 : groupedScoreExec [group5] (matrix 5 0x21) = (-11997626955873102074944512 : ℤ) := by
  decide +kernel

theorem host2 : groupedScoreExec groups (matrix 5 0x21) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x21) +
      groupedScoreExec [group1] (matrix 5 0x21) +
      groupedScoreExec [group2] (matrix 5 0x21) +
      groupedScoreExec [group3] (matrix 5 0x21) +
      groupedScoreExec [group4] (matrix 5 0x21) +
      groupedScoreExec [group5] (matrix 5 0x21) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-220834878739217765637120 : ℤ) := by
      rw [value2_0, value2_1, value2_2, value2_3, value2_4, value2_5]; decide
    _ < 0 := by decide

private theorem value3_0 : groupedScoreExec [group0] (matrix 5 0x61) = (3679370540651520000000000 : ℤ) := by
  decide +kernel

private theorem value3_1 : groupedScoreExec [group1] (matrix 5 0x61) = (-11945042197217456987506176 : ℤ) := by
  decide +kernel

private theorem value3_2 : groupedScoreExec [group2] (matrix 5 0x61) = (-3115654302839420713358592 : ℤ) := by
  decide +kernel

private theorem value3_3 : groupedScoreExec [group3] (matrix 5 0x61) = (18392765727256684356662784 : ℤ) := by
  decide +kernel

private theorem value3_4 : groupedScoreExec [group4] (matrix 5 0x61) = (-5695240390238168914624128 : ℤ) := by
  decide +kernel

private theorem value3_5 : groupedScoreExec [group5] (matrix 5 0x61) = (-1537432387327632946860864 : ℤ) := by
  decide +kernel

theorem host3 : groupedScoreExec groups (matrix 5 0x61) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x61) +
      groupedScoreExec [group1] (matrix 5 0x61) +
      groupedScoreExec [group2] (matrix 5 0x61) +
      groupedScoreExec [group3] (matrix 5 0x61) +
      groupedScoreExec [group4] (matrix 5 0x61) +
      groupedScoreExec [group5] (matrix 5 0x61) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221233009714475205686976 : ℤ) := by
      rw [value3_0, value3_1, value3_2, value3_3, value3_4, value3_5]; decide
    _ < 0 := by decide

end CheckFlagCertificate61To79
