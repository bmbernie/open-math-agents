import Erdos23Certificate85To86IndexedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue106_2 : scoreChunk 0xce5b3 2 = -4973779454931149371000698286080000 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue106_3 : scoreChunk 0xce5b3 3 = 1702469814983223649624527235200000 := by
  rw [← Erdos23Certificate85To86IndexedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
