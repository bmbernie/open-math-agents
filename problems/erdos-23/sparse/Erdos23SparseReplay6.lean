import Erdos23SparseRows

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private theorem value10_0 : groupedScoreExec [group0] (matrix 5 0x313) = (-56711102248627200000000000 : ℤ) := by
  decide +kernel

private theorem value10_1 : groupedScoreExec [group1] (matrix 5 0x313) = (-8133809639565506300236800 : ℤ) := by
  decide +kernel

private theorem value10_2 : groupedScoreExec [group2] (matrix 5 0x313) = (-2640385002406288740134400 : ℤ) := by
  decide +kernel

private theorem value10_3 : groupedScoreExec [group3] (matrix 5 0x313) = (40330748312694179474112000 : ℤ) := by
  decide +kernel

private theorem value10_4 : groupedScoreExec [group4] (matrix 5 0x313) = (0 : ℤ) := by
  decide +kernel

private theorem value10_5 : groupedScoreExec [group5] (matrix 5 0x313) = (26932198924906338734362560 : ℤ) := by
  decide +kernel

theorem host10 : groupedScoreExec groups (matrix 5 0x313) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x313) +
      groupedScoreExec [group1] (matrix 5 0x313) +
      groupedScoreExec [group2] (matrix 5 0x313) +
      groupedScoreExec [group3] (matrix 5 0x313) +
      groupedScoreExec [group4] (matrix 5 0x313) +
      groupedScoreExec [group5] (matrix 5 0x313) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-222349652998476831896640 : ℤ) := by
      rw [value10_0, value10_1, value10_2, value10_3, value10_4, value10_5]; decide
    _ < 0 := by decide

private theorem value11_0 : groupedScoreExec [group0] (matrix 5 0x33) = (5267456075059200000000000 : ℤ) := by
  decide +kernel

private theorem value11_1 : groupedScoreExec [group1] (matrix 5 0x33) = (28129401754175399500247040 : ℤ) := by
  decide +kernel

private theorem value11_2 : groupedScoreExec [group2] (matrix 5 0x33) = (2534769602310037190529024 : ℤ) := by
  decide +kernel

private theorem value11_3 : groupedScoreExec [group3] (matrix 5 0x33) = (-13108434834205132334833536 : ℤ) := by
  decide +kernel

private theorem value11_4 : groupedScoreExec [group4] (matrix 5 0x33) = (-5684837931393588648274176 : ℤ) := by
  decide +kernel

private theorem value11_5 : groupedScoreExec [group5] (matrix 5 0x33) = (-17358157696228817239368960 : ℤ) := by
  decide +kernel

theorem host11 : groupedScoreExec groups (matrix 5 0x33) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x33) +
      groupedScoreExec [group1] (matrix 5 0x33) +
      groupedScoreExec [group2] (matrix 5 0x33) +
      groupedScoreExec [group3] (matrix 5 0x33) +
      groupedScoreExec [group4] (matrix 5 0x33) +
      groupedScoreExec [group5] (matrix 5 0x33) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-219803030282901531700608 : ℤ) := by
      rw [value11_0, value11_1, value11_2, value11_3, value11_4, value11_5]; decide
    _ < 0 := by decide

end CheckFlagCertificate61To79
