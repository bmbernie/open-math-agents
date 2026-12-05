import Erdos23Certificate112To116Tables

namespace Erdos23Certificate112To116
set_option maxRecDepth 10000

set_option maxHeartbeats 0 in
private theorem value10_0 : scoreChunk 0x4b 0 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value10_1 : scoreChunk 0x4b 1 = -9337119462456065280000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue10_6 : refined6 0x4b = 8286923405138175930528240768 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue10_7 : refined7 0x4b = 2192211722548075947408442368 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue10_8 : refined8 0x4b = -1144724336401057131552763392 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value10_2 : scoreChunk 0x4b 2 = 9334410791285194746383919744 := by
  rw [refined_eq, refinedValue10_6, refinedValue10_7, refinedValue10_8]
  decide +kernel

theorem checked10 : computedScore 0x4b < 0 := by
  rw [← sumChunks, value10_0, value10_1, value10_2]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value11_0 : scoreChunk 0x44b 0 = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value11_1 : scoreChunk 0x44b 1 = -9387304581983328000000000000 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue11_6 : refined6 0x44b = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue11_7 : refined7 0x44b = -6535701040927316902579837440 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem refinedValue11_8 : refined8 0x44b = 15920297112343752032087050560 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem value11_2 : scoreChunk 0x44b 2 = 9384596071416435129507213120 := by
  rw [refined_eq, refinedValue11_6, refinedValue11_7, refinedValue11_8]
  decide +kernel

theorem checked11 : computedScore 0x44b < 0 := by
  rw [← sumChunks, value11_0, value11_1, value11_2]
  decide +kernel

end Erdos23Certificate112To116
