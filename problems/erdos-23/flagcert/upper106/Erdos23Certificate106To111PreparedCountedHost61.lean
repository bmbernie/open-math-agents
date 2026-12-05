import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked61_0 : scoreChunk 0x84033 0 = 0 := by
  decide +kernel

theorem checked61_1 : scoreChunk 0x84033 1 = 65254063183011010607136000 := by
  decide +kernel

theorem checked61_2 : scoreChunk 0x84033 2 = 0 := by
  decide +kernel

theorem checked61_3 : scoreChunk 0x84033 3 = -65254264738455086289873600 := by
  decide +kernel

theorem checked61_4 : scoreChunk 0x84033 4 = 0 := by
  decide +kernel
theorem checked61 : computedScore 0x84033 < 0 := by
  rw [← sumChunks, checked61_0, checked61_1, checked61_2, checked61_3, checked61_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
