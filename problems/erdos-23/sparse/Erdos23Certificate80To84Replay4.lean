import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value6_0 : score0 0x861 = (691642493300045212321777920 : ℤ) := by
  decide +kernel

private theorem value6_1 : score1 0x861 = (-304520837201774042555665344 : ℤ) := by
  decide +kernel

private theorem value6_2 : score2 0x861 = (0 : ℤ) := by
  decide +kernel

private theorem value6_3 : score3 0x861 = (0 : ℤ) := by
  decide +kernel

private theorem value6_4 : score4 0x861 = (-534146835055417213052453184 : ℤ) := by
  decide +kernel

private theorem value6_5 : score5 0x861 = (-5040473925647330653486080 : ℤ) := by
  decide +kernel

private theorem value6_6 : score6 0x861 = (143236284318167040000000000 : ℤ) := by
  decide +kernel

private theorem value6_7 : score7 0x861 = (358473725944709760000000000 : ℤ) := by
  decide +kernel

private theorem value6_8 : score8 0x861 = (-355832289980788053403525632 : ℤ) := by
  decide +kernel

private theorem value6_9 : score9 0x861 = (0 : ℤ) := by
  decide +kernel

private theorem value6_10 : score10 0x861 = (13080453942778129125497664 : ℤ) := by
  decide +kernel

private theorem value6_11 : score11 0x861 = (-9598100024815221258329760 : ℤ) := by
  decide +kernel

theorem host6 : computedScore 0x861 < 0 := by
  unfold computedScore
  rw [value6_0, value6_1, value6_2, value6_3, value6_4, value6_5, value6_6, value6_7, value6_8, value6_9, value6_10, value6_11]; decide

private theorem value7_0 : score0 0x1061 = (-532464323383915160774659200 : ℤ) := by
  decide +kernel

private theorem value7_1 : score1 0x1061 = (703392437217858465429209088 : ℤ) := by
  decide +kernel

private theorem value7_2 : score2 0x1061 = (0 : ℤ) := by
  decide +kernel

private theorem value7_3 : score3 0x1061 = (0 : ℤ) := by
  decide +kernel

private theorem value7_4 : score4 0x1061 = (-367472430201797415411130368 : ℤ) := by
  decide +kernel

private theorem value7_5 : score5 0x1061 = (1890177722117748995057280 : ℤ) := by
  decide +kernel

private theorem value7_6 : score6 0x1061 = (355336166866222080000000000 : ℤ) := by
  decide +kernel

private theorem value7_7 : score7 0x1061 = (384501521227824000000000000 : ℤ) := by
  decide +kernel

private theorem value7_8 : score8 0x1061 = (-593757845183023256049046656 : ℤ) := by
  decide +kernel

private theorem value7_9 : score9 0x1061 = (-125913886279251840000000000 : ℤ) := by
  decide +kernel

private theorem value7_10 : score10 0x1061 = (0 : ℤ) := by
  decide +kernel

private theorem value7_11 : score11 0x1061 = (171779101772932959233854464 : ℤ) := by
  decide +kernel

theorem host7 : computedScore 0x1061 < 0 := by
  unfold computedScore
  rw [value7_0, value7_1, value7_2, value7_3, value7_4, value7_5, value7_6, value7_7, value7_8, value7_9, value7_10, value7_11]; decide

end Erdos23Certificate80To84
