import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value32_0 : score0 0x1b3 = (0 : ℤ) := by
  decide +kernel

private theorem value32_1 : score1 0x1b3 = (0 : ℤ) := by
  decide +kernel

private theorem value32_2 : score2 0x1b3 = (216345513612856320000000000 : ℤ) := by
  decide +kernel

private theorem value32_3 : score3 0x1b3 = (-339315443986138766464881024 : ℤ) := by
  decide +kernel

private theorem value32_4 : score4 0x1b3 = (-288660707447894999599092480 : ℤ) := by
  decide +kernel

private theorem value32_5 : score5 0x1b3 = (-33078110137060607413502400 : ℤ) := by
  decide +kernel

private theorem value32_6 : score6 0x1b3 = (447613388494272000000000000 : ℤ) := by
  decide +kernel

private theorem value32_7 : score7 0x1b3 = (686778870993082560000000000 : ℤ) := by
  decide +kernel

private theorem value32_8 : score8 0x1b3 = (-702915592132354506392241216 : ℤ) := by
  decide +kernel

private theorem value32_9 : score9 0x1b3 = (-83265634474989120000000000 : ℤ) := by
  decide +kernel

private theorem value32_10 : score10 0x1b3 = (0 : ℤ) := by
  decide +kernel

private theorem value32_11 : score11 0x1b3 = (93789704415782283635776896 : ℤ) := by
  decide +kernel

theorem host32 : computedScore 0x1b3 < 0 := by
  unfold computedScore
  rw [value32_0, value32_1, value32_2, value32_3, value32_4, value32_5, value32_6, value32_7, value32_8, value32_9, value32_10, value32_11]; decide

private theorem value33_0 : score0 0x5b3 = (-98924397326371182075048000 : ℤ) := by
  decide +kernel

private theorem value33_1 : score1 0x5b3 = (0 : ℤ) := by
  decide +kernel

private theorem value33_2 : score2 0x5b3 = (138467392521131520000000000 : ℤ) := by
  decide +kernel

private theorem value33_3 : score3 0x5b3 = (-759048099014990431278168768 : ℤ) := by
  decide +kernel

private theorem value33_4 : score4 0x5b3 = (153366704035698502514354112 : ℤ) := by
  decide +kernel

private theorem value33_5 : score5 0x5b3 = (-38118584062707938066988480 : ℤ) := by
  decide +kernel

private theorem value33_6 : score6 0x5b3 = (590849672812439040000000000 : ℤ) := by
  decide +kernel

private theorem value33_7 : score7 0x5b3 = (413487020520383040000000000 : ℤ) := by
  decide +kernel

private theorem value33_8 : score8 0x5b3 = (-238785570595808289545065728 : ℤ) := by
  decide +kernel

private theorem value33_9 : score9 0x5b3 = (0 : ℤ) := by
  decide +kernel

private theorem value33_10 : score10 0x5b3 = (-208665464985808413441048960 : ℤ) := by
  decide +kernel

private theorem value33_11 : score11 0x5b3 = (44665536435688737283464288 : ℤ) := by
  decide +kernel

theorem host33 : computedScore 0x5b3 < 0 := by
  unfold computedScore
  rw [value33_0, value33_1, value33_2, value33_3, value33_4, value33_5, value33_6, value33_7, value33_8, value33_9, value33_10, value33_11]; decide

end Erdos23Certificate80To84
