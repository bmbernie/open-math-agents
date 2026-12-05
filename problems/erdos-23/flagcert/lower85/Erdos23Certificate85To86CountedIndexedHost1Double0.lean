import Erdos23Certificate85To86IndexedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue1_0 : scoreChunk 0x1 0 = -2389706688644352000000000000000 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue1_1 : scoreChunk 0x1 1 = 0 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
