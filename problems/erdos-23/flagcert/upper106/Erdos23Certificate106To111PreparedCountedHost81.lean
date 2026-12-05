import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked81_0 : scoreChunk 0xa4873 0 = 0 := by
  decide +kernel

theorem checked81_1 : scoreChunk 0xa4873 1 = 0 := by
  decide +kernel

theorem checked81_2 : scoreChunk 0xa4873 2 = -1617028764684537418560000 := by
  decide +kernel

theorem checked81_3 : scoreChunk 0xa4873 3 = 1616827261047203894112000 := by
  decide +kernel

theorem checked81_4 : scoreChunk 0xa4873 4 = 0 := by
  decide +kernel
theorem checked81 : computedScore 0xa4873 < 0 := by
  rw [← sumChunks, checked81_0, checked81_1, checked81_2, checked81_3, checked81_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
