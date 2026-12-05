import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value26_0 : score0 0x73 = (-121428461845280535464312640 : ℤ) := by
  decide +kernel

private theorem value26_1 : score1 0x73 = (0 : ℤ) := by
  decide +kernel

private theorem value26_2 : score2 0x73 = (164735355880972800000000000 : ℤ) := by
  decide +kernel

private theorem value26_3 : score3 0x73 = (134804453594420321066922336 : ℤ) := by
  decide +kernel

private theorem value26_4 : score4 0x73 = (-371666897562480675914922240 : ℤ) := by
  decide +kernel

private theorem value26_5 : score5 0x73 = (-15121421776941991960458240 : ℤ) := by
  decide +kernel

private theorem value26_6 : score6 0x73 = (-60140875787435520000000000 : ℤ) := by
  decide +kernel

private theorem value26_7 : score7 0x73 = (232475535142361280000000000 : ℤ) := by
  decide +kernel

private theorem value26_8 : score8 0x73 = (280721779561130231597565600 : ℤ) := by
  decide +kernel

private theorem value26_9 : score9 0x73 = (-104589760377120480000000000 : ℤ) := by
  decide +kernel

private theorem value26_10 : score10 0x73 = (-33198394502463034440480192 : ℤ) := by
  decide +kernel

private theorem value26_11 : score11 0x73 = (-109303462086839036584112160 : ℤ) := by
  decide +kernel

theorem host26 : computedScore 0x73 < 0 := by
  unfold computedScore
  rw [value26_0, value26_1, value26_2, value26_3, value26_4, value26_5, value26_6, value26_7, value26_8, value26_9, value26_10, value26_11]; decide

private theorem value27_0 : score0 0x473 = (1164034498250649211193589120 : ℤ) := by
  decide +kernel

private theorem value27_1 : score1 0x473 = (0 : ℤ) := by
  decide +kernel

private theorem value27_2 : score2 0x473 = (-1438515366140160000000000000 : ℤ) := by
  decide +kernel

private theorem value27_3 : score3 0x473 = (431928125544540612047062464 : ℤ) := by
  decide +kernel

private theorem value27_4 : score4 0x473 = (-76635123106310263404364224 : ℤ) := by
  decide +kernel

private theorem value27_5 : score5 0x473 = (36228406340590189071931200 : ℤ) := by
  decide +kernel

private theorem value27_6 : score6 0x473 = (-57386331858240000000000000 : ℤ) := by
  decide +kernel

private theorem value27_7 : score7 0x473 = (140195170047683520000000000 : ℤ) := by
  decide +kernel

private theorem value27_8 : score8 0x473 = (-201732677635349687679179712 : ℤ) := by
  decide +kernel

private theorem value27_9 : score9 0x473 = (-83265634474989120000000000 : ℤ) := by
  decide +kernel

private theorem value27_10 : score10 0x473 = (120331292382519902016896640 : ℤ) := by
  decide +kernel

private theorem value27_11 : score11 0x473 = (-37894024121526819272271168 : ℤ) := by
  decide +kernel

theorem host27 : computedScore 0x473 < 0 := by
  unfold computedScore
  rw [value27_0, value27_1, value27_2, value27_3, value27_4, value27_5, value27_6, value27_7, value27_8, value27_9, value27_10, value27_11]; decide

end Erdos23Certificate80To84
