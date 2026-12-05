import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue93_0 : scoreChunk 0x19b3 0 = -764268331341715200000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_1 : scoreChunk 0x19b3 1 = 118252292033194704000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_2 : scoreChunk 0x19b3 2 = 738332879402641313212091873280000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_3 : scoreChunk 0x19b3 3 = -829145478325006815281689121280000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_4 : scoreChunk 0x19b3 4 = -89690111099087717488670104320000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_5 : scoreChunk 0x19b3 5 = 60731141573171584767262127040000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_6 : scoreChunk 0x19b3 6 = 772599074454199041659409270240000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_7 : scoreChunk 0x19b3 7 = -6953312958793324955246091600000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue93_8 : scoreChunk 0x19b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked93 : compactScore 0x19b3 < 0 := by
  rw [← sumChunks, chunkValue93_0, chunkValue93_1, chunkValue93_2, chunkValue93_3, chunkValue93_4, chunkValue93_5, chunkValue93_6, chunkValue93_7, chunkValue93_8]
  decide +kernel

end Erdos23Certificate85To86Counted
