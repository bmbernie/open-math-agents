import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked17_0 : scoreChunk 0x44b 0 = 0 := by
  decide +kernel

theorem checked17_1 : scoreChunk 0x44b 1 = -16434537973427231162846400 := by
  decide +kernel

theorem checked17_2 : scoreChunk 0x44b 2 = 0 := by
  decide +kernel

theorem checked17_3 : scoreChunk 0x44b 3 = 18943527556567279805760000 := by
  decide +kernel

theorem checked17_4 : scoreChunk 0x44b 4 = -2509191148215870346044000 := by
  decide +kernel
theorem checked17 : computedScore 0x44b < 0 := by
  rw [← sumChunks, checked17_0, checked17_1, checked17_2, checked17_3, checked17_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
