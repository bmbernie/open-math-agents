import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked105_0 : scoreChunk 0x365b3 0 = 0 := by
  decide +kernel

theorem checked105_1 : scoreChunk 0x365b3 1 = 0 := by
  decide +kernel

theorem checked105_2 : scoreChunk 0x365b3 2 = -480408009060716202268800 := by
  decide +kernel

theorem checked105_3 : scoreChunk 0x365b3 3 = 7806485944404505655904000 := by
  decide +kernel

theorem checked105_4 : scoreChunk 0x365b3 4 = -7326279561232382489145600 := by
  decide +kernel
theorem checked105 : computedScore 0x365b3 < 0 := by
  rw [← sumChunks, checked105_0, checked105_1, checked105_2, checked105_3, checked105_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
