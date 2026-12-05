import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked50_0 : scoreChunk 0x1b13 0 = 8086865026463374057008000 := by
  decide +kernel

theorem checked50_1 : scoreChunk 0x1b13 1 = -13321520257718256889459200 := by
  decide +kernel

theorem checked50_2 : scoreChunk 0x1b13 2 = -1224412093942316559052800 := by
  decide +kernel

theorem checked50_3 : scoreChunk 0x1b13 3 = 6458865926296626606902400 := by
  decide +kernel

theorem checked50_4 : scoreChunk 0x1b13 4 = 0 := by
  decide +kernel
theorem checked50 : computedScore 0x1b13 < 0 := by
  rw [← sumChunks, checked50_0, checked50_1, checked50_2, checked50_3, checked50_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
