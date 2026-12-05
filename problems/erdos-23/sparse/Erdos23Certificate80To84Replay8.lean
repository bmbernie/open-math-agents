import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value14_0 : score0 0x88b = (-469598959012147977612821760 : ℤ) := by
  decide +kernel

private theorem value14_1 : score1 0x88b = (0 : ℤ) := by
  decide +kernel

private theorem value14_2 : score2 0x88b = (296744550412907520000000000 : ℤ) := by
  decide +kernel

private theorem value14_3 : score3 0x88b = (0 : ℤ) := by
  decide +kernel

private theorem value14_4 : score4 0x88b = (-137486661090345057678840576 : ℤ) := by
  decide +kernel

private theorem value14_5 : score5 0x88b = (19531836461883406282258560 : ℤ) := by
  decide +kernel

private theorem value14_6 : score6 0x88b = (-206590794689664000000000000 : ℤ) := by
  decide +kernel

private theorem value14_7 : score7 0x88b = (-177462240566688000000000000 : ℤ) := by
  decide +kernel

private theorem value14_8 : score8 0x88b = (1144555905841696699863625344 : ℤ) := by
  decide +kernel

private theorem value14_9 : score9 0x88b = (-125913886279251840000000000 : ℤ) := by
  decide +kernel

private theorem value14_10 : score10 0x88b = (-80458851692959406428075776 : ℤ) := by
  decide +kernel

private theorem value14_11 : score11 0x88b = (-266024312110272169922130432 : ℤ) := by
  decide +kernel

theorem host14 : computedScore 0x88b < 0 := by
  unfold computedScore
  rw [value14_0, value14_1, value14_2, value14_3, value14_4, value14_5, value14_6, value14_7, value14_8, value14_9, value14_10, value14_11]; decide

private theorem value15_0 : score0 0x108b = (344476829148560864747893440 : ℤ) := by
  decide +kernel

private theorem value15_1 : score1 0x108b = (-832756139373990616302797664 : ℤ) := by
  decide +kernel

private theorem value15_2 : score2 0x108b = (148372275206453760000000000 : ℤ) := by
  decide +kernel

private theorem value15_3 : score3 0x108b = (0 : ℤ) := by
  decide +kernel

private theorem value15_4 : score4 0x108b = (299471564784699499023881280 : ℤ) := by
  decide +kernel

private theorem value15_5 : score5 0x108b = (-2205207342470707160900160 : ℤ) := by
  decide +kernel

private theorem value15_6 : score6 0x108b = (-66109054300692480000000000 : ℤ) := by
  decide +kernel

private theorem value15_7 : score7 0x108b = (-59154080188896000000000000 : ℤ) := by
  decide +kernel

private theorem value15_8 : score8 0x108b = (224927884922812052827743744 : ℤ) := by
  decide +kernel

private theorem value15_9 : score9 0x108b = (0 : ℤ) := by
  decide +kernel

private theorem value15_10 : score10 0x108b = (-24186273168246919271336256 : ℤ) := by
  decide +kernel

private theorem value15_11 : score11 0x108b = (-35547870834033158845667808 : ℤ) := by
  decide +kernel

theorem host15 : computedScore 0x108b < 0 := by
  unfold computedScore
  rw [value15_0, value15_1, value15_2, value15_3, value15_4, value15_5, value15_6, value15_7, value15_8, value15_9, value15_10, value15_11]; decide

end Erdos23Certificate80To84
