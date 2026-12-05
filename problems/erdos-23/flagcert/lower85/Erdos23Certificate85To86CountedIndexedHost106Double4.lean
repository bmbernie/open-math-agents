import Erdos23Certificate85To86IndexedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue106_4 : scoreChunk 0xce5b3 4 = 0 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue106_5 : scoreChunk 0xce5b3 5 = 563625773416728207457491431520000 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
