import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue13_4 : scoreChunk 0x1061 4 = 281629700910616033270434142080000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue13_5 : scoreChunk 0x1061 5 = -163259282389607302883836420800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
