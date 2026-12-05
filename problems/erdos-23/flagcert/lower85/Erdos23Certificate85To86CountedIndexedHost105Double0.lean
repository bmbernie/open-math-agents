import Erdos23Certificate85To86IndexedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue105_0 : scoreChunk 0x365b3 0 = 7673658654183984000000000000000 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue105_1 : scoreChunk 0x365b3 1 = 34622835169595904000000000000000 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
