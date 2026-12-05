import Erdos23SparseRows

namespace CheckFlagCertificate61To79
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 8192


private theorem value4_0 : groupedScoreExec [group0] (matrix 5 0x3) = (10359674393333760000000000 : ℤ) := by
  decide +kernel

private theorem value4_1 : groupedScoreExec [group1] (matrix 5 0x3) = (-4036960597685936987506176 : ℤ) := by
  decide +kernel

private theorem value4_2 : groupedScoreExec [group2] (matrix 5 0x3) = (1373000201251270144869888 : ℤ) := by
  decide +kernel

private theorem value4_3 : groupedScoreExec [group3] (matrix 5 0x3) = (2184138175734124356662784 : ℤ) := by
  decide +kernel

private theorem value4_4 : groupedScoreExec [group4] (matrix 5 0x3) = (-17728849760049320979981312 : ℤ) := by
  decide +kernel

private theorem value4_5 : groupedScoreExec [group5] (matrix 5 0x3) = (7627567804465529446282944 : ℤ) := by
  decide +kernel

theorem host4 : groupedScoreExec groups (matrix 5 0x3) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0x3) +
      groupedScoreExec [group1] (matrix 5 0x3) +
      groupedScoreExec [group2] (matrix 5 0x3) +
      groupedScoreExec [group3] (matrix 5 0x3) +
      groupedScoreExec [group4] (matrix 5 0x3) +
      groupedScoreExec [group5] (matrix 5 0x3) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221429782950574019671872 : ℤ) := by
      rw [value4_0, value4_1, value4_2, value4_3, value4_4, value4_5]; decide
    _ < 0 := by decide

private theorem value5_0 : groupedScoreExec [group0] (matrix 5 0xb) = (13384460592645120000000000 : ℤ) := by
  decide +kernel

private theorem value5_1 : groupedScoreExec [group1] (matrix 5 0xb) = (15092378428717359412296192 : ℤ) := by
  decide +kernel

private theorem value5_2 : groupedScoreExec [group2] (matrix 5 0xb) = (1901077201732527892896768 : ℤ) := by
  decide +kernel

private theorem value5_3 : groupedScoreExec [group3] (matrix 5 0xb) = (-10656424931724589124574720 : ℤ) := by
  decide +kernel

private theorem value5_4 : groupedScoreExec [group4] (matrix 5 0xb) = (-18465256637833673066876928 : ℤ) := by
  decide +kernel

private theorem value5_5 : groupedScoreExec [group5] (matrix 5 0xb) = (-1477540507213317966762816 : ℤ) := by
  decide +kernel

theorem host5 : groupedScoreExec groups (matrix 5 0xb) < 0 := by
  calc
    _ = groupedScoreExec [group0] (matrix 5 0xb) +
      groupedScoreExec [group1] (matrix 5 0xb) +
      groupedScoreExec [group2] (matrix 5 0xb) +
      groupedScoreExec [group3] (matrix 5 0xb) +
      groupedScoreExec [group4] (matrix 5 0xb) +
      groupedScoreExec [group5] (matrix 5 0xb) := by
      simp [groupedScoreExec, groups, add_assoc]
    _ = (-221305853676572853021504 : ℤ) := by
      rw [value5_0, value5_1, value5_2, value5_3, value5_4, value5_5]; decide
    _ < 0 := by decide

end CheckFlagCertificate61To79
