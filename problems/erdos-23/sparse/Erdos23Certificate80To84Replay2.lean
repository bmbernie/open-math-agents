import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value2_0 : score0 0x21 = (1608168889564861777710480000 : ℤ) := by
  decide +kernel

private theorem value2_1 : score1 0x21 = (332990799909813065219234112 : ℤ) := by
  decide +kernel

private theorem value2_2 : score2 0x21 = (0 : ℤ) := by
  decide +kernel

private theorem value2_3 : score3 0x21 = (0 : ℤ) := by
  decide +kernel

private theorem value2_4 : score4 0x21 = (-1241374995046943585884750464 : ℤ) := by
  decide +kernel

private theorem value2_5 : score5 0x21 = (0 : ℤ) := by
  decide +kernel

private theorem value2_6 : score6 0x21 = (0 : ℤ) := by
  decide +kernel

private theorem value2_7 : score7 0x21 = (121857405189125760000000000 : ℤ) := by
  decide +kernel

private theorem value2_8 : score8 0x21 = (0 : ℤ) := by
  decide +kernel

private theorem value2_9 : score9 0x21 = (-844841559551109120000000000 : ℤ) := by
  decide +kernel

private theorem value2_10 : score10 0x21 = (0 : ℤ) := by
  decide +kernel

private theorem value2_11 : score11 0x21 = (20490218517723355873422720 : ℤ) := by
  decide +kernel

theorem host2 : computedScore 0x21 < 0 := by
  unfold computedScore
  rw [value2_0, value2_1, value2_2, value2_3, value2_4, value2_5, value2_6, value2_7, value2_8, value2_9, value2_10, value2_11]; decide

private theorem value3_0 : score0 0x4021 = (-835480441279632003964416000 : ℤ) := by
  decide +kernel

private theorem value3_1 : score1 0x4021 = (2393481400987858395657702336 : ℤ) := by
  decide +kernel

private theorem value3_2 : score2 0x4021 = (0 : ℤ) := by
  decide +kernel

private theorem value3_3 : score3 0x4021 = (0 : ℤ) := by
  decide +kernel

private theorem value3_4 : score4 0x4021 = (-2257298468105160867179240448 : ℤ) := by
  decide +kernel

private theorem value3_5 : score5 0x4021 = (0 : ℤ) := by
  decide +kernel

private theorem value3_6 : score6 0x4021 = (0 : ℤ) := by
  decide +kernel

private theorem value3_7 : score7 0x4021 = (631765576417409280000000000 : ℤ) := by
  decide +kernel

private theorem value3_8 : score8 0x4021 = (0 : ℤ) := by
  decide +kernel

private theorem value3_9 : score9 0x4021 = (0 : ℤ) := by
  decide +kernel

private theorem value3_10 : score10 0x4021 = (0 : ℤ) := by
  decide +kernel

private theorem value3_11 : score11 0x4021 = (64831451407334874696329280 : ℤ) := by
  decide +kernel

theorem host3 : computedScore 0x4021 < 0 := by
  unfold computedScore
  rw [value3_0, value3_1, value3_2, value3_3, value3_4, value3_5, value3_6, value3_7, value3_8, value3_9, value3_10, value3_11]; decide

end Erdos23Certificate80To84
