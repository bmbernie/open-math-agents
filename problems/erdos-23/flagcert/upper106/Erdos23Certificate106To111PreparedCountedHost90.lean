import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked90_0 : scoreChunk 0x109b3 0 = 0 := by
  decide +kernel

theorem checked90_1 : scoreChunk 0x109b3 1 = -7655991105728697835742400 := by
  decide +kernel

theorem checked90_2 : scoreChunk 0x109b3 2 = 2119625813177177836934400 := by
  decide +kernel

theorem checked90_3 : scoreChunk 0x109b3 3 = 3599202222558036147489600 := by
  decide +kernel

theorem checked90_4 : scoreChunk 0x109b3 4 = 1936961559195240953947200 := by
  decide +kernel
theorem checked90 : computedScore 0x109b3 < 0 := by
  rw [← sumChunks, checked90_0, checked90_1, checked90_2, checked90_3, checked90_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
