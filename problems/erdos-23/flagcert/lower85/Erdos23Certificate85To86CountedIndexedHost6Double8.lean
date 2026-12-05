import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue6_8 : scoreChunk 0x461 8 = -3662812086807931257030969600000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
