import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked69_0 : scoreChunk 0x873 0 = 18058725881056105961035200 := by
  decide +kernel

theorem checked69_1 : scoreChunk 0x873 1 = -19062274641537903822326400 := by
  decide +kernel

theorem checked69_2 : scoreChunk 0x873 2 = 197126739740296508275200 := by
  decide +kernel

theorem checked69_3 : scoreChunk 0x873 3 = 806220196581531117753600 := by
  decide +kernel

theorem checked69_4 : scoreChunk 0x873 4 = 0 := by
  decide +kernel
theorem checked69 : computedScore 0x873 < 0 := by
  rw [← sumChunks, checked69_0, checked69_1, checked69_2, checked69_3, checked69_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
