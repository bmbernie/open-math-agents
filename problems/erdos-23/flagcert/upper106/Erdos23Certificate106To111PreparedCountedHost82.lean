import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked82_0 : scoreChunk 0x1b3 0 = 0 := by
  decide +kernel

theorem checked82_1 : scoreChunk 0x1b3 1 = -1547103862705500598464000 := by
  decide +kernel

theorem checked82_2 : scoreChunk 0x1b3 2 = -280874216485175286048000 := by
  decide +kernel

theorem checked82_3 : scoreChunk 0x1b3 3 = 1827776505490271482488000 := by
  decide +kernel

theorem checked82_4 : scoreChunk 0x1b3 4 = 0 := by
  decide +kernel
theorem checked82 : computedScore 0x1b3 < 0 := by
  rw [← sumChunks, checked82_0, checked82_1, checked82_2, checked82_3, checked82_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
