import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked89_0 : scoreChunk 0x9b3 0 = 42940331266146049329984000 := by
  decide +kernel

theorem checked89_1 : scoreChunk 0x9b3 1 = -2010145163799124027584000 := by
  decide +kernel

theorem checked89_2 : scoreChunk 0x9b3 2 = -770700375312648014863200 := by
  decide +kernel

theorem checked89_3 : scoreChunk 0x9b3 3 = -38578209046406272160832000 := by
  decide +kernel

theorem checked89_4 : scoreChunk 0x9b3 4 = -1581478310790866780716800 := by
  decide +kernel
theorem checked89 : computedScore 0x9b3 < 0 := by
  rw [← sumChunks, checked89_0, checked89_1, checked89_2, checked89_3, checked89_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
