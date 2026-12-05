import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value18_0 : score0 0x113 = (169525115563117116284254080 : ℤ) := by
  decide +kernel

private theorem value18_1 : score1 0x113 = (129740823450329383697202336 : ℤ) := by
  decide +kernel

private theorem value18_2 : score2 0x113 = (0 : ℤ) := by
  decide +kernel

private theorem value18_3 : score3 0x113 = (0 : ℤ) := by
  decide +kernel

private theorem value18_4 : score4 0x113 = (232553618580530789893612800 : ℤ) := by
  decide +kernel

private theorem value18_5 : score5 0x113 = (-11026036712353535804500800 : ℤ) := by
  decide +kernel

private theorem value18_6 : score6 0x113 = (2754543929195520000000000 : ℤ) := by
  decide +kernel

private theorem value18_7 : score7 0x113 = (-59154080188896000000000000 : ℤ) := by
  decide +kernel

private theorem value18_8 : score8 0x113 = (-276280952509522331728807296 : ℤ) := by
  decide +kernel

private theorem value18_9 : score9 0x113 = (-125913886279251840000000000 : ℤ) := by
  decide +kernel

private theorem value18_10 : score10 0x113 = (-21764770263908025104253888 : ℤ) := by
  decide +kernel

private theorem value18_11 : score11 0x113 = (-43147548725908577605966080 : ℤ) := by
  decide +kernel

theorem host18 : computedScore 0x113 < 0 := by
  unfold computedScore
  rw [value18_0, value18_1, value18_2, value18_3, value18_4, value18_5, value18_6, value18_7, value18_8, value18_9, value18_10, value18_11]; decide

private theorem value19_0 : score0 0x2113 = (-308446090333830173457089280 : ℤ) := by
  decide +kernel

private theorem value19_1 : score1 0x2113 = (-106505036564742942335844096 : ℤ) := by
  decide +kernel

private theorem value19_2 : score2 0x2113 = (0 : ℤ) := by
  decide +kernel

private theorem value19_3 : score3 0x2113 = (0 : ℤ) := by
  decide +kernel

private theorem value19_4 : score4 0x2113 = (-71633159917712837774624448 : ℤ) := by
  decide +kernel

private theorem value19_5 : score5 0x2113 = (-17011599499059740955515520 : ℤ) := by
  decide +kernel

private theorem value19_6 : score6 0x2113 = (286472568636334080000000000 : ℤ) := by
  decide +kernel

private theorem value19_7 : score7 0x2113 = (85181875472010240000000000 : ℤ) := by
  decide +kernel

private theorem value19_8 : score8 0x2113 = (157801336504754693054895360 : ℤ) := by
  decide +kernel

private theorem value19_9 : score9 0x2113 = (0 : ℤ) := by
  decide +kernel

private theorem value19_10 : score10 0x2113 = (-17973255934409930398749120 : ℤ) := by
  decide +kernel

private theorem value19_11 : score11 0x2113 = (-10593751721233210462104480 : ℤ) := by
  decide +kernel

theorem host19 : computedScore 0x2113 < 0 := by
  unfold computedScore
  rw [value19_0, value19_1, value19_2, value19_3, value19_4, value19_5, value19_6, value19_7, value19_8, value19_9, value19_10, value19_11]; decide

end Erdos23Certificate80To84
