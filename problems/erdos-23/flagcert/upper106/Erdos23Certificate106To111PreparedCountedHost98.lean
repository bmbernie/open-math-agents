import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked98_0 : scoreChunk 0x25b3 0 = 31529193491758777548019200 := by
  decide +kernel

theorem checked98_1 : scoreChunk 0x25b3 1 = 0 := by
  decide +kernel

theorem checked98_2 : scoreChunk 0x25b3 2 = 1557173721049400842214400 := by
  decide +kernel

theorem checked98_3 : scoreChunk 0x25b3 3 = -33086569092930570216288000 := by
  decide +kernel

theorem checked98_4 : scoreChunk 0x25b3 4 = 0 := by
  decide +kernel
theorem checked98 : computedScore 0x25b3 < 0 := by
  rw [← sumChunks, checked98_0, checked98_1, checked98_2, checked98_3, checked98_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
