import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked91_0 : scoreChunk 0x209b3 0 = 0 := by
  decide +kernel

theorem checked91_1 : scoreChunk 0x209b3 1 = -1449759001171964485824000 := by
  decide +kernel

theorem checked91_2 : scoreChunk 0x209b3 2 = 18524178009418036815052800 := by
  decide +kernel

theorem checked91_3 : scoreChunk 0x209b3 3 = -13911664006593013161830400 := by
  decide +kernel

theorem checked91_4 : scoreChunk 0x209b3 4 = -3162956621581733561433600 := by
  decide +kernel
theorem checked91 : computedScore 0x209b3 < 0 := by
  rw [← sumChunks, checked91_0, checked91_1, checked91_2, checked91_3, checked91_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
