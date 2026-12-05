import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value30_0 : score0 0x4073 = (-124371737396924760049174560 : ℤ) := by
  decide +kernel

private theorem value30_1 : score1 0x4073 = (-748008948853271558693146368 : ℤ) := by
  decide +kernel

private theorem value30_2 : score2 0x4073 = (99991216469168640000000000 : ℤ) := by
  decide +kernel

private theorem value30_3 : score3 0x4073 = (-419323675653195678933077664 : ℤ) := by
  decide +kernel

private theorem value30_4 : score4 0x4073 = (663940287525682630804520256 : ℤ) := by
  decide +kernel

private theorem value30_5 : score5 0x4073 = (-28037636211413276760016320 : ℤ) := by
  decide +kernel

private theorem value30_6 : score6 0x4073 = (223577148919703040000000000 : ℤ) := by
  decide +kernel

private theorem value30_7 : score7 0x4073 = (376811490803267520000000000 : ℤ) := by
  decide +kernel

private theorem value30_8 : score8 0x4073 = (210603471646668943425312576 : ℤ) := by
  decide +kernel

private theorem value30_9 : score9 0x4073 = (0 : ℤ) := by
  decide +kernel

private theorem value30_10 : score10 0x4073 = (-47497251984931288271143104 : ℤ) := by
  decide +kernel

private theorem value30_11 : score11 0x4073 = (-210387097716771895002490176 : ℤ) := by
  decide +kernel

theorem host30 : computedScore 0x4073 < 0 := by
  unfold computedScore
  rw [value30_0, value30_1, value30_2, value30_3, value30_4, value30_5, value30_6, value30_7, value30_8, value30_9, value30_10, value30_11]; decide

private theorem value31_0 : score0 0x4873 = (0 : ℤ) := by
  decide +kernel

private theorem value31_1 : score1 0x4873 = (108749805409305927931680000 : ℤ) := by
  decide +kernel

private theorem value31_2 : score2 0x4873 = (103220315463767040000000000 : ℤ) := by
  decide +kernel

private theorem value31_3 : score3 0x4873 = (-1203383372497751935111450752 : ℤ) := by
  decide +kernel

private theorem value31_4 : score4 0x4873 = (605192647965244059291707136 : ℤ) := by
  decide +kernel

private theorem value31_5 : score5 0x4873 = (-45994324571531892213060480 : ℤ) := by
  decide +kernel

private theorem value31_6 : score6 0x4873 = (372781611751127040000000000 : ℤ) := by
  decide +kernel

private theorem value31_7 : score7 0x4873 = (395149255661825280000000000 : ℤ) := by
  decide +kernel

private theorem value31_8 : score8 0x4873 = (-255153953471826779791255296 : ℤ) := by
  decide +kernel

private theorem value31_9 : score9 0x4873 = (0 : ℤ) := by
  decide +kernel

private theorem value31_10 : score10 0x4873 = (-55326066459809081748016128 : ℤ) := by
  decide +kernel

private theorem value31_11 : score11 0x4873 = (-27939740149102544916753600 : ℤ) := by
  decide +kernel

theorem host31 : computedScore 0x4873 < 0 := by
  unfold computedScore
  rw [value31_0, value31_1, value31_2, value31_3, value31_4, value31_5, value31_6, value31_7, value31_8, value31_9, value31_10, value31_11]; decide

end Erdos23Certificate80To84
