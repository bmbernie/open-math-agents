import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked18_0 : scoreChunk 0x844b 0 = 0 := by
  decide +kernel

theorem checked18_1 : scoreChunk 0x844b 1 = -25621078115758274958758400 := by
  decide +kernel

theorem checked18_2 : scoreChunk 0x844b 2 = 0 := by
  decide +kernel

theorem checked18_3 : scoreChunk 0x844b 3 = 0 := by
  decide +kernel

theorem checked18_4 : scoreChunk 0x844b 4 = 25620876558006885110880000 := by
  decide +kernel
theorem checked18 : computedScore 0x844b < 0 := by
  rw [← sumChunks, checked18_0, checked18_1, checked18_2, checked18_3, checked18_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
