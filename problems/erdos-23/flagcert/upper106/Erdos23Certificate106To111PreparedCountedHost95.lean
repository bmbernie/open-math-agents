import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked95_0 : scoreChunk 0x119b3 0 = 0 := by
  decide +kernel

theorem checked95_1 : scoreChunk 0x119b3 1 = -522485054291975605982400 := by
  decide +kernel

theorem checked95_2 : scoreChunk 0x119b3 2 = 3752928511741153088332800 := by
  decide +kernel

theorem checked95_3 : scoreChunk 0x119b3 3 = -6966306070350384455366400 := by
  decide +kernel

theorem checked95_4 : scoreChunk 0x119b3 4 = 3735661005490898976981600 := by
  decide +kernel
theorem checked95 : computedScore 0x119b3 < 0 := by
  rw [← sumChunks, checked95_0, checked95_1, checked95_2, checked95_3, checked95_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
