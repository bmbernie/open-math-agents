import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked19_0 : scoreChunk 0x1044b 0 = -14074539340723272277152000 := by
  decide +kernel

theorem checked19_1 : scoreChunk 0x1044b 1 = 13391902170271398516513600 := by
  decide +kernel

theorem checked19_2 : scoreChunk 0x1044b 2 = 0 := by
  decide +kernel

theorem checked19_3 : scoreChunk 0x1044b 3 = 5809300373066087543395200 := by
  decide +kernel

theorem checked19_4 : scoreChunk 0x1044b 4 = -5126864635697795981858400 := by
  decide +kernel
theorem checked19 : computedScore 0x1044b < 0 := by
  rw [← sumChunks, checked19_0, checked19_1, checked19_2, checked19_3, checked19_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
