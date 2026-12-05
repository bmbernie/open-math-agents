import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked106_0 : scoreChunk 0xce5b3 0 = 0 := by
  decide +kernel

theorem checked106_1 : scoreChunk 0xce5b3 1 = 0 := by
  decide +kernel

theorem checked106_2 : scoreChunk 0xce5b3 2 = -15844370533690220736393600 := by
  decide +kernel

theorem checked106_3 : scoreChunk 0xce5b3 3 = 0 := by
  decide +kernel

theorem checked106_4 : scoreChunk 0xce5b3 4 = 15844168883610019421568000 := by
  decide +kernel
theorem checked106 : computedScore 0xce5b3 < 0 := by
  rw [← sumChunks, checked106_0, checked106_1, checked106_2, checked106_3, checked106_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
