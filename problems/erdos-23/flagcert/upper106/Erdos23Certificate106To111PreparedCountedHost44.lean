import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked44_0 : scoreChunk 0x713 0 = -2659977264234872234222400 := by
  decide +kernel

theorem checked44_1 : scoreChunk 0x713 1 = 4490300848095442608883200 := by
  decide +kernel

theorem checked44_2 : scoreChunk 0x713 2 = -9322559423266821120820800 := by
  decide +kernel

theorem checked44_3 : scoreChunk 0x713 3 = 7492034402073030322502400 := by
  decide +kernel

theorem checked44_4 : scoreChunk 0x713 4 = 0 := by
  decide +kernel
theorem checked44 : computedScore 0x713 < 0 := by
  rw [← sumChunks, checked44_0, checked44_1, checked44_2, checked44_3, checked44_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
