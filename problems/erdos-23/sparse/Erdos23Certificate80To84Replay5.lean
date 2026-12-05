import Erdos23Certificate80To84Data

namespace Erdos23Certificate80To84
open Erdos23Enumeration
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem value8_0 : score0 0x3 = (-623646832327360522106912640 : ℤ) := by
  decide +kernel

private theorem value8_1 : score1 0x3 = (0 : ℤ) := by
  decide +kernel

private theorem value8_2 : score2 0x3 = (0 : ℤ) := by
  decide +kernel

private theorem value8_3 : score3 0x3 = (0 : ℤ) := by
  decide +kernel

private theorem value8_4 : score4 0x3 = (1324942909508325793051130688 : ℤ) := by
  decide +kernel

private theorem value8_5 : score5 0x3 = (945088861058874497528640 : ℤ) := by
  decide +kernel

private theorem value8_6 : score6 0x3 = (-34431799114944000000000000 : ℤ) := by
  decide +kernel

private theorem value8_7 : score7 0x3 = (-133096680425016000000000000 : ℤ) := by
  decide +kernel

private theorem value8_8 : score8 0x3 = (-291118248811279560432218688 : ℤ) := by
  decide +kernel

private theorem value8_9 : score9 0x3 = (-286352547828621120000000000 : ℤ) := by
  decide +kernel

private theorem value8_10 : score10 0x3 = (0 : ℤ) := by
  decide +kernel

private theorem value8_11 : score11 0x3 = (40048971758435627913606912 : ℤ) := by
  decide +kernel

theorem host8 : computedScore 0x3 < 0 := by
  unfold computedScore
  rw [value8_0, value8_1, value8_2, value8_3, value8_4, value8_5, value8_6, value8_7, value8_8, value8_9, value8_10, value8_11]; decide

private theorem value9_0 : score0 0xb = (-355717529669163384725365440 : ℤ) := by
  decide +kernel

private theorem value9_1 : score1 0xb = (0 : ℤ) := by
  decide +kernel

private theorem value9_2 : score2 0xb = (277860554030062080000000000 : ℤ) := by
  decide +kernel

private theorem value9_3 : score3 0xb = (0 : ℤ) := by
  decide +kernel

private theorem value9_4 : score4 0xb = (-949292142530304434138944128 : ℤ) := by
  decide +kernel

private theorem value9_5 : score5 0xb = (23627221526471862438216000 : ℤ) := by
  decide +kernel

private theorem value9_6 : score6 0xb = (-103295397344832000000000000 : ℤ) := by
  decide +kernel

private theorem value9_7 : score7 0xb = (-133096680425016000000000000 : ℤ) := by
  decide +kernel

private theorem value9_8 : score8 0xb = (-674951506085685010891218048 : ℤ) := by
  decide +kernel

private theorem value9_9 : score9 0xb = (1758732669642453120000000000 : ℤ) := by
  decide +kernel

private theorem value9_10 : score10 0xb = (0 : ℤ) := by
  decide +kernel

private theorem value9_11 : score11 0xb = (153423770815765004856285600 : ℤ) := by
  decide +kernel

theorem host9 : computedScore 0xb < 0 := by
  unfold computedScore
  rw [value9_0, value9_1, value9_2, value9_3, value9_4, value9_5, value9_6, value9_7, value9_8, value9_9, value9_10, value9_11]; decide

end Erdos23Certificate80To84
