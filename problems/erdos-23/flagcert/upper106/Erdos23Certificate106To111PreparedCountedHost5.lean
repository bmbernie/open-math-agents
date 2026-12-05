import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked5_0 : scoreChunk 0x61 0 = -49252949800777497580867200 := by
  decide +kernel

theorem checked5_1 : scoreChunk 0x61 1 = 18318706500300334289664000 := by
  decide +kernel

theorem checked5_2 : scoreChunk 0x61 2 = 0 := by
  decide +kernel

theorem checked5_3 : scoreChunk 0x61 3 = 30934041542084671060636800 := by
  decide +kernel

theorem checked5_4 : scoreChunk 0x61 4 = 0 := by
  decide +kernel
theorem checked5 : computedScore 0x61 < 0 := by
  rw [← sumChunks, checked5_0, checked5_1, checked5_2, checked5_3, checked5_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
