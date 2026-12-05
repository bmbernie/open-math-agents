import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value22_0 : score0 0x713 = (-183619365061136020958652480 : ℤ) := by
  decide +kernel

private theorem value22_1 : score1 0x713 = (109159540024934727931680000 : ℤ) := by
  decide +kernel

private theorem value22_2 : score2 0x713 = (353788425067714560000000000 : ℤ) := by
  decide +kernel

private theorem value22_3 : score3 0x713 = (0 : ℤ) := by
  decide +kernel

private theorem value22_4 : score4 0x713 = (-144353745869256413600517792 : ℤ) := by
  decide +kernel

private theorem value22_5 : score5 0x713 = (-21106984563648197111472960 : ℤ) := by
  decide +kernel

private theorem value22_6 : score6 0x713 = (-28922711256552960000000000 : ℤ) := by
  decide +kernel

private theorem value22_7 : score7 0x713 = (-195800005425245760000000000 : ℤ) := by
  decide +kernel

private theorem value22_8 : score8 0x713 = (-75501679196159824219402560 : ℤ) := by
  decide +kernel

private theorem value22_9 : score9 0x713 = (0 : ℤ) := by
  decide +kernel

private theorem value22_10 : score10 0x713 = (15371842732885596338119200 : ℤ) := by
  decide +kernel

private theorem value22_11 : score11 0x713 = (168275075754562114412422656 : ℤ) := by
  decide +kernel

theorem host22 : computedScore 0x713 < 0 := by
  unfold computedScore
  rw [value22_0, value22_1, value22_2, value22_3, value22_4, value22_5, value22_6, value22_7, value22_8, value22_9, value22_10, value22_11]; decide

private theorem value23_0 : score0 0x1b13 = (-98924397326371182075048000 : ℤ) := by
  decide +kernel

private theorem value23_1 : score1 0x1b13 = (0 : ℤ) := by
  decide +kernel

private theorem value23_2 : score2 0x1b13 = (283553119170478080000000000 : ℤ) := by
  decide +kernel

private theorem value23_3 : score3 0x1b13 = (-301087101815382587952937536 : ℤ) := by
  decide +kernel

private theorem value23_4 : score4 0x1b13 = (31217201418310961880051456 : ℤ) := by
  decide +kernel

private theorem value23_5 : score5 0x1b13 = (-39063672923766812564517120 : ℤ) := by
  decide +kernel

private theorem value23_6 : score6 0x1b13 = (-91818130973184000000000000 : ℤ) := by
  decide +kernel

private theorem value23_7 : score7 0x1b13 = (95829609906011520000000000 : ℤ) := by
  decide +kernel

private theorem value23_8 : score8 0x1b13 = (-126734277528751665631305216 : ℤ) := by
  decide +kernel

private theorem value23_9 : score9 0x1b13 = (0 : ℤ) := by
  decide +kernel

private theorem value23_10 : score10 0x1b13 = (38254905286254988990834560 : ℤ) := by
  decide +kernel

private theorem value23_11 : score11 0x1b13 = (206061698123263075047847200 : ℤ) := by
  decide +kernel

theorem host23 : computedScore 0x1b13 < 0 := by
  unfold computedScore
  rw [value23_0, value23_1, value23_2, value23_3, value23_4, value23_5, value23_6, value23_7, value23_8, value23_9, value23_10, value23_11]; decide

end Erdos23Certificate80To84
