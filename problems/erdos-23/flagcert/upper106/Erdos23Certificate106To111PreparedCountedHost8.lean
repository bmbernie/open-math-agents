import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked8_0 : scoreChunk 0x10461 0 = -57643263003601791507482400 := by
  decide +kernel

theorem checked8_1 : scoreChunk 0x10461 1 = 53209042072742121998865600 := by
  decide +kernel

theorem checked8_2 : scoreChunk 0x10461 2 = 0 := by
  decide +kernel

theorem checked8_3 : scoreChunk 0x10461 3 = 4434019273564775003150400 := by
  decide +kernel

theorem checked8_4 : scoreChunk 0x10461 4 = 0 := by
  decide +kernel
theorem checked8 : computedScore 0x10461 < 0 := by
  rw [← sumChunks, checked8_0, checked8_1, checked8_2, checked8_3, checked8_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
