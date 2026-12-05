import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value20_0 : score0 0x6113 = (0 : ℤ) := by
  decide +kernel

private theorem value20_1 : score1 0x6113 = (327478620074804183795040000 : ℤ) := by
  decide +kernel

private theorem value20_2 : score2 0x6113 = (0 : ℤ) := by
  decide +kernel

private theorem value20_3 : score3 0x6113 = (0 : ℤ) := by
  decide +kernel

private theorem value20_4 : score4 0x6113 = (754512722190698681552348160 : ℤ) := by
  decide +kernel

private theorem value20_5 : score5 0x6113 = (-35913376720237230906088320 : ℤ) := by
  decide +kernel

private theorem value20_6 : score6 0x6113 = (429708852954501120000000000 : ℤ) := by
  decide +kernel

private theorem value20_7 : score7 0x6113 = (-188109975000689280000000000 : ℤ) := by
  decide +kernel

private theorem value20_8 : score8 0x6113 = (-1740329804110378058092779264 : ℤ) := by
  decide +kernel

private theorem value20_9 : score9 0x6113 = (0 : ℤ) := by
  decide +kernel

private theorem value20_10 : score10 0x6113 = (22749085976988568233028608 : ℤ) := by
  decide +kernel

private theorem value20_11 : score11 0x6113 = (427192797404635821978914880 : ℤ) := by
  decide +kernel

theorem host20 : computedScore 0x6113 < 0 := by
  unfold computedScore
  rw [value20_0, value20_1, value20_2, value20_3, value20_4, value20_5, value20_6, value20_7, value20_8, value20_9, value20_10, value20_11]; decide

private theorem value21_0 : score0 0x313 = (-409194979948594550328710400 : ℤ) := by
  decide +kernel

private theorem value21_1 : score1 0x313 = (0 : ℤ) := by
  decide +kernel

private theorem value21_2 : score2 0x313 = (0 : ℤ) := by
  decide +kernel

private theorem value21_3 : score3 0x313 = (0 : ℤ) := by
  decide +kernel

private theorem value21_4 : score4 0x313 = (1256547491910937025293364640 : ℤ) := by
  decide +kernel

private theorem value21_5 : score5 0x313 = (-29927813933531025755073600 : ℤ) := by
  decide +kernel

private theorem value21_6 : score6 0x313 = (-172158995574720000000000000 : ℤ) := by
  decide +kernel

private theorem value21_7 : score7 0x313 = (-221827800708360000000000000 : ℤ) := by
  decide +kernel

private theorem value21_8 : score8 0x313 = (-100333835132676128983137600 : ℤ) := by
  decide +kernel

private theorem value21_9 : score9 0x313 = (0 : ℤ) := by
  decide +kernel

private theorem value21_10 : score10 0x313 = (-31560751833329486300813280 : ℤ) := by
  decide +kernel

private theorem value21_11 : score11 0x313 = (-294246404266061100174441120 : ℤ) := by
  decide +kernel

theorem host21 : computedScore 0x313 < 0 := by
  unfold computedScore
  rw [value21_0, value21_1, value21_2, value21_3, value21_4, value21_5, value21_6, value21_7, value21_8, value21_9, value21_10, value21_11]; decide

end Erdos23Certificate80To84
