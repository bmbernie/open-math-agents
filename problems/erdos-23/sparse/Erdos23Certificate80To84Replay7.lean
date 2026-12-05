import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value12_0 : score0 0x84b = (-1038699185993428572991224000 : ℤ) := by
  decide +kernel

private theorem value12_1 : score1 0x84b = (0 : ℤ) := by
  decide +kernel

private theorem value12_2 : score2 0x84b = (700018583353689600000000000 : ℤ) := by
  decide +kernel

private theorem value12_3 : score3 0x84b = (0 : ℤ) := by
  decide +kernel

private theorem value12_4 : score4 0x84b = (-334020651597401995804685184 : ℤ) := by
  decide +kernel

private theorem value12_5 : score5 0x84b = (68991486857297838319590720 : ℤ) := by
  decide +kernel

private theorem value12_6 : score6 0x84b = (-241022593804608000000000000 : ℤ) := by
  decide +kernel

private theorem value12_7 : score7 0x84b = (-133096680425016000000000000 : ℤ) := by
  decide +kernel

private theorem value12_8 : score8 0x84b = (-149637558557789917139958048 : ℤ) := by
  decide +kernel

private theorem value12_9 : score9 0x84b = (1006295655667246560000000000 : ℤ) := by
  decide +kernel

private theorem value12_10 : score10 0x84b = (111867695793082906014115008 : ℤ) := by
  decide +kernel

private theorem value12_11 : score11 0x84b = (6591488858898800694026112 : ℤ) := by
  decide +kernel

theorem host12 : computedScore 0x84b < 0 := by
  unfold computedScore
  rw [value12_0, value12_1, value12_2, value12_3, value12_4, value12_5, value12_6, value12_7, value12_8, value12_9, value12_10, value12_11]; decide

private theorem value13_0 : score0 0x8b = (257073791278533921063408960 : ℤ) := by
  decide +kernel

private theorem value13_1 : score1 0x8b = (0 : ℤ) := by
  decide +kernel

private theorem value13_2 : score2 0x8b = (213116414618257920000000000 : ℤ) := by
  decide +kernel

private theorem value13_3 : score3 0x8b = (0 : ℤ) := by
  decide +kernel

private theorem value13_4 : score4 0x8b = (-425763258311295699647396544 : ℤ) := by
  decide +kernel

private theorem value13_5 : score5 0x8b = (10711007092000577638657920 : ℤ) := by
  decide +kernel

private theorem value13_6 : score6 0x8b = (-137727196459776000000000000 : ℤ) := by
  decide +kernel

private theorem value13_7 : score7 0x8b = (-177462240566688000000000000 : ℤ) := by
  decide +kernel

private theorem value13_8 : score8 0x8b = (178695098677912711097716128 : ℤ) := by
  decide +kernel

private theorem value13_9 : score9 0x8b = (110682367777729440000000000 : ℤ) := by
  decide +kernel

private theorem value13_10 : score10 0x8b = (20821997224197617894624640 : ℤ) := by
  decide +kernel

private theorem value13_11 : score11 0x8b = (-52858094347417240508457600 : ℤ) := by
  decide +kernel

theorem host13 : computedScore 0x8b < 0 := by
  unfold computedScore
  rw [value13_0, value13_1, value13_2, value13_3, value13_4, value13_5, value13_6, value13_7, value13_8, value13_9, value13_10, value13_11]; decide

end Erdos23Certificate80To84
