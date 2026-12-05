import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue7_0 : scoreChunk 0x8461 0 = -405657477085135968000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_1 : scoreChunk 0x8461 1 = -139700787431031288000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_2 : scoreChunk 0x8461 2 = -13502265943656546441310020480000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_3 : scoreChunk 0x8461 3 = 572235157620710773785574181280000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_4 : scoreChunk 0x8461 4 = -832941506383276038538982290560000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_5 : scoreChunk 0x8461 5 = 508798957915953367152225452640000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_6 : scoreChunk 0x8461 6 = 271271322182640366807765874560000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_7 : scoreChunk 0x8461 7 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue7_8 : scoreChunk 0x8461 8 = 39354249608964123595046208000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked7 : compactScore 0x8461 < 0 := by
  rw [← sumChunks, chunkValue7_0, chunkValue7_1, chunkValue7_2, chunkValue7_3, chunkValue7_4, chunkValue7_5, chunkValue7_6, chunkValue7_7, chunkValue7_8]
  decide +kernel

end Erdos23Certificate85To86Counted
