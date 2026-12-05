import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue98_0 : scoreChunk 0x25b3 0 = -76994949689913024000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_1 : scoreChunk 0x25b3 1 = 777397531881158496000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_2 : scoreChunk 0x25b3 2 = 718307557962160428539714384640000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_3 : scoreChunk 0x25b3 3 = -87925463364881232643430021760000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_4 : scoreChunk 0x25b3 4 = -855613420069722996012951312000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_5 : scoreChunk 0x25b3 5 = -129727783038765845751325200000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_6 : scoreChunk 0x25b3 6 = -333963612909862435205062655760000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_7 : scoreChunk 0x25b3 7 = -11622034748781514366613599680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue98_8 : scoreChunk 0x25b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked98 : compactScore 0x25b3 < 0 := by
  rw [← sumChunks, chunkValue98_0, chunkValue98_1, chunkValue98_2, chunkValue98_3, chunkValue98_4, chunkValue98_5, chunkValue98_6, chunkValue98_7, chunkValue98_8]
  decide +kernel

end Erdos23Certificate85To86Counted
