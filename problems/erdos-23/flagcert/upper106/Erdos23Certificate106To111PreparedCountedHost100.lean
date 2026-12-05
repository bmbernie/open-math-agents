import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked100_0 : scoreChunk 0x825b3 0 = 0 := by
  decide +kernel

theorem checked100_1 : scoreChunk 0x825b3 1 = -7334546445424700429683200 := by
  decide +kernel

theorem checked100_2 : scoreChunk 0x825b3 2 = 4998967597287578426594400 := by
  decide +kernel

theorem checked100_3 : scoreChunk 0x825b3 3 = 2335377232413333456177600 := by
  decide +kernel

theorem checked100_4 : scoreChunk 0x825b3 4 = 0 := by
  decide +kernel
theorem checked100 : computedScore 0x825b3 < 0 := by
  rw [← sumChunks, checked100_0, checked100_1, checked100_2, checked100_3, checked100_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
