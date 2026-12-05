import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked84_0 : scoreChunk 0x5b3 0 = 24864857643831618483273600 := by
  decide +kernel

theorem checked84_1 : scoreChunk 0x5b3 1 = -4198283913169351447526400 := by
  decide +kernel

theorem checked84_2 : scoreChunk 0x5b3 2 = -2963440109807042269332000 := by
  decide +kernel

theorem checked84_3 : scoreChunk 0x5b3 3 = -17703335208532210765262400 := by
  decide +kernel

theorem checked84_4 : scoreChunk 0x5b3 4 = 0 := by
  decide +kernel
theorem checked84 : computedScore 0x5b3 < 0 := by
  rw [← sumChunks, checked84_0, checked84_1, checked84_2, checked84_3, checked84_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
