import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked80_0 : scoreChunk 0x34873 0 = 0 := by
  decide +kernel

theorem checked80_1 : scoreChunk 0x34873 1 = -5083244700973768469400000 := by
  decide +kernel

theorem checked80_2 : scoreChunk 0x34873 2 = 11978709868523671872436800 := by
  decide +kernel

theorem checked80_3 : scoreChunk 0x34873 3 = -8175889250178234118663200 := by
  decide +kernel

theorem checked80_4 : scoreChunk 0x34873 4 = 1280222512596052226359200 := by
  decide +kernel
theorem checked80 : computedScore 0x34873 < 0 := by
  rw [← sumChunks, checked80_0, checked80_1, checked80_2, checked80_3, checked80_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
