import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue9_0 : scoreChunk 0x20461 0 = -330408910089054720000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_1 : scoreChunk 0x20461 1 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_2 : scoreChunk 0x20461 2 = 453781416829848886312490880000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_3 : scoreChunk 0x20461 3 = 337740759922636804845292917120000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_4 : scoreChunk 0x20461 4 = 256353020507049115640822203680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_5 : scoreChunk 0x20461 5 = -108393374746630310856149695680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_6 : scoreChunk 0x20461 6 = -171549270343175396685992027280000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_7 : scoreChunk 0x20461 7 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue9_8 : scoreChunk 0x20461 8 = 15661660331301711751931860800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked9 : compactScore 0x20461 < 0 := by
  rw [← sumChunks, chunkValue9_0, chunkValue9_1, chunkValue9_2, chunkValue9_3, chunkValue9_4, chunkValue9_5, chunkValue9_6, chunkValue9_7, chunkValue9_8]
  decide +kernel

end Erdos23Certificate85To86Counted
