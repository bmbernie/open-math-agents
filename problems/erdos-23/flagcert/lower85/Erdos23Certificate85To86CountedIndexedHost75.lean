import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue75_0 : scoreChunk 0x84073 0 = -2172383394317136000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_1 : scoreChunk 0x84073 1 = 194633909380798272000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_2 : scoreChunk 0x84073 2 = 86265754895013522283607644800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_3 : scoreChunk 0x84073 3 = -140091680205641343200657217120000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_4 : scoreChunk 0x84073 4 = -110670796746643927170865229280000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_5 : scoreChunk 0x84073 5 = 46089603472826470448347228080000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_6 : scoreChunk 0x84073 6 = -17348378320289501419885575240000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_7 : scoreChunk 0x84073 7 = 2161457650770309962183836800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue75_8 : scoreChunk 0x84073 8 = -59009780723391633972902899680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked75 : compactScore 0x84073 < 0 := by
  rw [← sumChunks, chunkValue75_0, chunkValue75_1, chunkValue75_2, chunkValue75_3, chunkValue75_4, chunkValue75_5, chunkValue75_6, chunkValue75_7, chunkValue75_8]
  decide +kernel

end Erdos23Certificate85To86Counted
