import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue8_0 : scoreChunk 0x10461 0 = -151359173484733368000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_1 : scoreChunk 0x10461 1 = -281229377406382944000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_2 : scoreChunk 0x10461 2 = 453781416829848886312490880000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_3 : scoreChunk 0x10461 3 = 899540466778680327408057909120000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_4 : scoreChunk 0x10461 4 = -232481720285176040830281438000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_5 : scoreChunk 0x10461 5 = 70165652765162570286197899680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_6 : scoreChunk 0x10461 6 = -291853966881716272833070286400000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_7 : scoreChunk 0x10461 7 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue8_8 : scoreChunk 0x10461 8 = -13377995121143068714653339600000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked8 : compactScore 0x10461 < 0 := by
  rw [← sumChunks, chunkValue8_0, chunkValue8_1, chunkValue8_2, chunkValue8_3, chunkValue8_4, chunkValue8_5, chunkValue8_6, chunkValue8_7, chunkValue8_8]
  decide +kernel

end Erdos23Certificate85To86Counted
