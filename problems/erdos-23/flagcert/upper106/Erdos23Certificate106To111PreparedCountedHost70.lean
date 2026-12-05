import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked70_0 : scoreChunk 0x20873 0 = 6589733566518344436474000 := by
  decide +kernel

theorem checked70_1 : scoreChunk 0x20873 1 = -33564202334984350292721600 := by
  decide +kernel

theorem checked70_2 : scoreChunk 0x20873 2 = 14482203503319004338388800 := by
  decide +kernel

theorem checked70_3 : scoreChunk 0x20873 3 = 12492063603516829678752000 := by
  decide +kernel

theorem checked70_4 : scoreChunk 0x20873 4 = 0 := by
  decide +kernel
theorem checked70 : computedScore 0x20873 < 0 := by
  rw [← sumChunks, checked70_0, checked70_1, checked70_2, checked70_3, checked70_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
