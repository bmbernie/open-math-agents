import Erdos23Certificate85To86IndexedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue106_0 : scoreChunk 0xce5b3 0 = 0 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue106_1 : scoreChunk 0xce5b3 1 = 7191893262203496000000000000000 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
