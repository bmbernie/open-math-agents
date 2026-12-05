import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked76_0 : scoreChunk 0x104073 0 = -8681762689657818764980800 := by
  decide +kernel

theorem checked76_1 : scoreChunk 0x104073 1 = 41745037106403932254065600 := by
  decide +kernel

theorem checked76_2 : scoreChunk 0x104073 2 = -23996875794396357190113600 := by
  decide +kernel

theorem checked76_3 : scoreChunk 0x104073 3 = -9066600332467711860712800 := by
  decide +kernel

theorem checked76_4 : scoreChunk 0x104073 4 = 0 := by
  decide +kernel
theorem checked76 : computedScore 0x104073 < 0 := by
  rw [← sumChunks, checked76_0, checked76_1, checked76_2, checked76_3, checked76_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
