import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked103_0 : scoreChunk 0x65b3 0 = 0 := by
  decide +kernel

theorem checked103_1 : scoreChunk 0x65b3 1 = 0 := by
  decide +kernel

theorem checked103_2 : scoreChunk 0x65b3 2 = -358932610257279364728000 := by
  decide +kernel

theorem checked103_3 : scoreChunk 0x65b3 3 = 358730962961009155660800 := by
  decide +kernel

theorem checked103_4 : scoreChunk 0x65b3 4 = 0 := by
  decide +kernel
theorem checked103 : computedScore 0x65b3 < 0 := by
  rw [← sumChunks, checked103_0, checked103_1, checked103_2, checked103_3, checked103_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
