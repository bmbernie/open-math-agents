import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue95_0 : scoreChunk 0x119b3 0 = 192651507895858704000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_1 : scoreChunk 0x119b3 1 = -954038123114087088000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_2 : scoreChunk 0x119b3 2 = 1032171242461647395610001403520000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_3 : scoreChunk 0x119b3 3 = -1277615417545864806766751671200000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_4 : scoreChunk 0x119b3 4 = 369840703741498345084909266240000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_5 : scoreChunk 0x119b3 5 = 156752799924131447527627567200000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_6 : scoreChunk 0x119b3 6 = 234314402753620781293755826080000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_7 : scoreChunk 0x119b3 7 = 245780948416142599414733892960000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue95_8 : scoreChunk 0x119b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked95 : compactScore 0x119b3 < 0 := by
  rw [← sumChunks, chunkValue95_0, chunkValue95_1, chunkValue95_2, chunkValue95_3, chunkValue95_4, chunkValue95_5, chunkValue95_6, chunkValue95_7, chunkValue95_8]
  decide +kernel

end Erdos23Certificate85To86Counted
