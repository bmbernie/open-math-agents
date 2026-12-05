import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked102_0 : scoreChunk 0x1825b3 0 = 0 := by
  decide +kernel

theorem checked102_1 : scoreChunk 0x1825b3 1 = -11563248899832628128422400 := by
  decide +kernel

theorem checked102_2 : scoreChunk 0x1825b3 2 = 13765204571863478731473600 := by
  decide +kernel

theorem checked102_3 : scoreChunk 0x1825b3 3 = -2202156865720908080697600 := by
  decide +kernel

theorem checked102_4 : scoreChunk 0x1825b3 4 = 0 := by
  decide +kernel
theorem checked102 : computedScore 0x1825b3 < 0 := by
  rw [← sumChunks, checked102_0, checked102_1, checked102_2, checked102_3, checked102_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
