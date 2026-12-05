import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked101_0 : scoreChunk 0x8a5b3 0 = 0 := by
  decide +kernel

theorem checked101_1 : scoreChunk 0x8a5b3 1 = 0 := by
  decide +kernel

theorem checked101_2 : scoreChunk 0x8a5b3 2 = -5800170851979691331894400 := by
  decide +kernel

theorem checked101_3 : scoreChunk 0x8a5b3 3 = 1376370474657119290963200 := by
  decide +kernel

theorem checked101_4 : scoreChunk 0x8a5b3 4 = 4423598850514079328768000 := by
  decide +kernel
theorem checked101 : computedScore 0x8a5b3 < 0 := by
  rw [← sumChunks, checked101_0, checked101_1, checked101_2, checked101_3, checked101_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
