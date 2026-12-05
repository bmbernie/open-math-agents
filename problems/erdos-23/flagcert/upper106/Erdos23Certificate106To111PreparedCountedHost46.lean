import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked46_0 : scoreChunk 0x10713 0 = -58015978964184290980423200 := by
  decide +kernel

theorem checked46_1 : scoreChunk 0x10713 1 = 86086635506382784129536000 := by
  decide +kernel

theorem checked46_2 : scoreChunk 0x10713 2 = -11708965153658806181683200 := by
  decide +kernel

theorem checked46_3 : scoreChunk 0x10713 3 = -16361892933235456992264000 := by
  decide +kernel

theorem checked46_4 : scoreChunk 0x10713 4 = 0 := by
  decide +kernel
theorem checked46 : computedScore 0x10713 < 0 := by
  rw [← sumChunks, checked46_0, checked46_1, checked46_2, checked46_3, checked46_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
