import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue56_0 : scoreChunk 0x61b13 0 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue56_1 : scoreChunk 0x61b13 1 = -214971299076036888000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue56_2 : scoreChunk 0x61b13 2 = -925521987913237509734753573760000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue56_3 : scoreChunk 0x61b13 3 = 1452948973671715535963130876000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

end Erdos23Certificate85To86Counted
