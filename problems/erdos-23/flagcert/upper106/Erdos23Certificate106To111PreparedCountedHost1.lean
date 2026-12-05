import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked1_0 : scoreChunk 0x1 0 = -1522111126132999547520000 := by
  decide +kernel

theorem checked1_1 : scoreChunk 0x1 1 = 1521909292490336972352000 := by
  decide +kernel

theorem checked1_2 : scoreChunk 0x1 2 = 0 := by
  decide +kernel

theorem checked1_3 : scoreChunk 0x1 3 = 0 := by
  decide +kernel

theorem checked1_4 : scoreChunk 0x1 4 = 0 := by
  decide +kernel
theorem checked1 : computedScore 0x1 < 0 := by
  rw [← sumChunks, checked1_0, checked1_1, checked1_2, checked1_3, checked1_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
