import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked7_0 : scoreChunk 0x8461 0 = -11471070095839025393731200 := by
  decide +kernel

theorem checked7_1 : scoreChunk 0x8461 1 = 785614637127238901443200 := by
  decide +kernel

theorem checked7_2 : scoreChunk 0x8461 2 = 0 := by
  decide +kernel

theorem checked7_3 : scoreChunk 0x8461 3 = 9892624564047259480243200 := by
  decide +kernel

theorem checked7_4 : scoreChunk 0x8461 4 = 792629236529366180352000 := by
  decide +kernel
theorem checked7 : computedScore 0x8461 < 0 := by
  rw [← sumChunks, checked7_0, checked7_1, checked7_2, checked7_3, checked7_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
