import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked35_0 : scoreChunk 0x2113 0 = 4644531115900180882490400 := by
  decide +kernel

theorem checked35_1 : scoreChunk 0x2113 1 = 18050551725600028316088000 := by
  decide +kernel

theorem checked35_2 : scoreChunk 0x2113 2 = 18892896990870597552417600 := by
  decide +kernel

theorem checked35_3 : scoreChunk 0x2113 3 = -41588181689171857912444800 := by
  decide +kernel

theorem checked35_4 : scoreChunk 0x2113 4 = 0 := by
  decide +kernel
theorem checked35 : computedScore 0x2113 < 0 := by
  rw [← sumChunks, checked35_0, checked35_1, checked35_2, checked35_3, checked35_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
