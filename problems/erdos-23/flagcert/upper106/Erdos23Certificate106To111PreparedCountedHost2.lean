import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked2_0 : scoreChunk 0x21 0 = 1610317503967919949177600 := by
  decide +kernel

theorem checked2_1 : scoreChunk 0x21 1 = -1610519286180695814144000 := by
  decide +kernel

theorem checked2_2 : scoreChunk 0x21 2 = 0 := by
  decide +kernel

theorem checked2_3 : scoreChunk 0x21 3 = 0 := by
  decide +kernel

theorem checked2_4 : scoreChunk 0x21 4 = 0 := by
  decide +kernel
theorem checked2 : computedScore 0x21 < 0 := by
  rw [← sumChunks, checked2_0, checked2_1, checked2_2, checked2_3, checked2_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
