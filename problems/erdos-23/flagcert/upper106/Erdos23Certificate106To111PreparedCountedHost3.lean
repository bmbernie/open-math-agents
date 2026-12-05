import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked3_0 : scoreChunk 0x4021 0 = -201903441547593744000 := by
  decide +kernel

theorem checked3_1 : scoreChunk 0x4021 1 = 0 := by
  decide +kernel

theorem checked3_2 : scoreChunk 0x4021 2 = 0 := by
  decide +kernel

theorem checked3_3 : scoreChunk 0x4021 3 = 0 := by
  decide +kernel

theorem checked3_4 : scoreChunk 0x4021 4 = 0 := by
  decide +kernel
theorem checked3 : computedScore 0x4021 < 0 := by
  rw [← sumChunks, checked3_0, checked3_1, checked3_2, checked3_3, checked3_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
