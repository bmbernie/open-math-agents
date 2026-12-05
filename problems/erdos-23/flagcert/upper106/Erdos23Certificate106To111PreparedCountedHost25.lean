import Erdos23Certificate106To111PreparedCountedParts
namespace Erdos23Certificate106To111PreparedCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem checked25_0 : scoreChunk 0x88b 0 = -72476063757895846566700800 := by
  decide +kernel

theorem checked25_1 : scoreChunk 0x88b 1 = 7721479507827066620390400 := by
  decide +kernel

theorem checked25_2 : scoreChunk 0x88b 2 = 0 := by
  decide +kernel

theorem checked25_3 : scoreChunk 0x88b 3 = 64754382327923494365710400 := by
  decide +kernel

theorem checked25_4 : scoreChunk 0x88b 4 = 0 := by
  decide +kernel
theorem checked25 : computedScore 0x88b < 0 := by
  rw [← sumChunks, checked25_0, checked25_1, checked25_2, checked25_3, checked25_4]
  decide +kernel
end Erdos23Certificate106To111PreparedCounted
