import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked41_0 : scoreChunk 0x66113 0 = -40209131830387963081132800 := by
  decide +kernel

theorem checked41_1 : scoreChunk 0x66113 1 = 45712490481173641157808000 := by
  decide +kernel

theorem checked41_2 : scoreChunk 0x66113 2 = -5503560356122347409915200 := by
  decide +kernel

theorem checked41_3 : scoreChunk 0x66113 3 = 0 := by
  decide +kernel

theorem checked41_4 : scoreChunk 0x66113 4 = 0 := by
  decide +kernel
theorem checked41 : computedScore 0x66113 < 0 := by
  rw [← sumChunks, checked41_0, checked41_1, checked41_2, checked41_3, checked41_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
