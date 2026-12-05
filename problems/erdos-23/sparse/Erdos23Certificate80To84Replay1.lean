import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value0_0 : score0 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_1 : score1 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_2 : score2 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_3 : score3 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_4 : score4 0x0 = (3165444922057722786027047040 : ℤ) := by
  decide +kernel

private theorem value0_5 : score5 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_6 : score6 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_7 : score7 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_8 : score8 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_9 : score9 0x0 = (-3168155848316659200000000000 : ℤ) := by
  decide +kernel

private theorem value0_10 : score10 0x0 = (0 : ℤ) := by
  decide +kernel

private theorem value0_11 : score11 0x0 = (0 : ℤ) := by
  decide +kernel

theorem host0 : computedScore 0x0 < 0 := by
  unfold computedScore
  rw [value0_0, value0_1, value0_2, value0_3, value0_4, value0_5, value0_6, value0_7, value0_8, value0_9, value0_10, value0_11]; decide

private theorem value1_0 : score0 0x1 = (-517002261549770905978608000 : ℤ) := by
  decide +kernel

private theorem value1_1 : score1 0x1 = (0 : ℤ) := by
  decide +kernel

private theorem value1_2 : score2 0x1 = (0 : ℤ) := by
  decide +kernel

private theorem value1_3 : score3 0x1 = (0 : ℤ) := by
  decide +kernel

private theorem value1_4 : score4 0x1 = (791935638369545114710417152 : ℤ) := by
  decide +kernel

private theorem value1_5 : score5 0x1 = (0 : ℤ) := by
  decide +kernel

private theorem value1_6 : score6 0x1 = (0 : ℤ) := by
  decide +kernel

private theorem value1_7 : score7 0x1 = (-88731120283344000000000000 : ℤ) := by
  decide +kernel

private theorem value1_8 : score8 0x1 = (0 : ℤ) := by
  decide +kernel

private theorem value1_9 : score9 0x1 = (-194963436819486720000000000 : ℤ) := by
  decide +kernel

private theorem value1_10 : score10 0x1 = (0 : ℤ) := by
  decide +kernel

private theorem value1_11 : score11 0x1 = (6052564804357172258055360 : ℤ) := by
  decide +kernel

theorem host1 : computedScore 0x1 < 0 := by
  unfold computedScore
  rw [value1_0, value1_1, value1_2, value1_3, value1_4, value1_5, value1_6, value1_7, value1_8, value1_9, value1_10, value1_11]; decide

end Erdos23Certificate80To84
