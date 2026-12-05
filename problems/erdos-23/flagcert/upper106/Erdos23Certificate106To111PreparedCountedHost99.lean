import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked99_0 : scoreChunk 0xa5b3 0 = 15203904932907908172230400 := by
  decide +kernel

theorem checked99_1 : scoreChunk 0xa5b3 1 = -22959573576996650805230400 := by
  decide +kernel

theorem checked99_2 : scoreChunk 0xa5b3 2 = 334902156086635171401600 := by
  decide +kernel

theorem checked99_3 : scoreChunk 0xa5b3 3 = 6140342384880245054712000 := by
  decide +kernel

theorem checked99_4 : scoreChunk 0xa5b3 4 = 1280222512596052226359200 := by
  decide +kernel
theorem checked99 : computedScore 0xa5b3 < 0 := by
  rw [← sumChunks, checked99_0, checked99_1, checked99_2, checked99_3, checked99_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
