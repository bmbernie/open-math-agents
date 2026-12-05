import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked13_0 : scoreChunk 0x1061 0 = -65858762065701925300492800 := by
  decide +kernel

theorem checked13_1 : scoreChunk 0x1061 1 = 35549745287833888737916800 := by
  decide +kernel

theorem checked13_2 : scoreChunk 0x1061 2 = 0 := by
  decide +kernel

theorem checked13_3 : scoreChunk 0x1061 3 = 30308815063645880173560000 := by
  decide +kernel

theorem checked13_4 : scoreChunk 0x1061 4 = 0 := by
  decide +kernel
theorem checked13 : computedScore 0x1061 < 0 := by
  rw [← sumChunks, checked13_0, checked13_1, checked13_2, checked13_3, checked13_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
