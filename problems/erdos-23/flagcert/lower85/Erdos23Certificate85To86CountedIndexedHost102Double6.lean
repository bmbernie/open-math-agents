import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue102_6 : scoreChunk 0x1825b3 6 = -122268319344172919615452376160000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue102_7 : scoreChunk 0x1825b3 7 = -216624836107139424149379026448000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
