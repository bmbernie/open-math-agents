import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue97_0 : scoreChunk 0x499b3 0 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_1 : scoreChunk 0x499b3 1 = 61523443770665184000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_2 : scoreChunk 0x499b3 2 = -198110810910701062522663764480000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_3 : scoreChunk 0x499b3 3 = 960328327035125987909202355200000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_4 : scoreChunk 0x499b3 4 = -319973396606888625259371709920000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_5 : scoreChunk 0x499b3 5 = -525213396500157469076037135840000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_6 : scoreChunk 0x499b3 6 = -5881908588745571430965772240000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_7 : scoreChunk 0x499b3 7 = 27185373683500473490415113440000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue97_8 : scoreChunk 0x499b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked97 : compactScore 0x499b3 < 0 := by
  rw [← sumChunks, chunkValue97_0, chunkValue97_1, chunkValue97_2, chunkValue97_3, chunkValue97_4, chunkValue97_5, chunkValue97_6, chunkValue97_7, chunkValue97_8]
  decide +kernel

end Erdos23Certificate85To86Counted
