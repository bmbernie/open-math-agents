import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked58_0 : scoreChunk 0x33 0 = 75269998885921123638067200 := by
  decide +kernel

theorem checked58_1 : scoreChunk 0x33 1 = -3464811674258619635712000 := by
  decide +kernel

theorem checked58_2 : scoreChunk 0x33 2 = 0 := by
  decide +kernel

theorem checked58_3 : scoreChunk 0x33 3 = -71805388893478576749072000 := by
  decide +kernel

theorem checked58_4 : scoreChunk 0x33 4 = 0 := by
  decide +kernel
theorem checked58 : computedScore 0x33 < 0 := by
  rw [← sumChunks, checked58_0, checked58_1, checked58_2, checked58_3, checked58_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
