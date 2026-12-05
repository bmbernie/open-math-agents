import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked24_0 : scoreChunk 0x8b 0 = -10474350591458850840729600 := by
  decide +kernel

theorem checked24_1 : scoreChunk 0x8b 1 = -4116927259212884510270400 := by
  decide +kernel

theorem checked24_2 : scoreChunk 0x8b 2 = 0 := by
  decide +kernel

theorem checked24_3 : scoreChunk 0x8b 3 = 14591076228203702903808000 := by
  decide +kernel

theorem checked24_4 : scoreChunk 0x8b 4 = 0 := by
  decide +kernel
theorem checked24 : computedScore 0x8b < 0 := by
  rw [← sumChunks, checked24_0, checked24_1, checked24_2, checked24_3, checked24_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
