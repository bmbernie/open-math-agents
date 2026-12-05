import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked62_0 : scoreChunk 0x73 0 = -18668538667392166420233600 := by
  decide +kernel

theorem checked62_1 : scoreChunk 0x73 1 = -1850343785474678060126400 := by
  decide +kernel

theorem checked62_2 : scoreChunk 0x73 2 = 356526948419502662784000 := by
  decide +kernel

theorem checked62_3 : scoreChunk 0x73 3 = 20162153906844330313344000 := by
  decide +kernel

theorem checked62_4 : scoreChunk 0x73 4 = 0 := by
  decide +kernel
theorem checked62 : computedScore 0x73 < 0 := by
  rw [← sumChunks, checked62_0, checked62_1, checked62_2, checked62_3, checked62_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
