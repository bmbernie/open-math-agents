import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue96_0 : scoreChunk 0x319b3 0 = -164160479968686432000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_1 : scoreChunk 0x319b3 1 = -2293974803967018480000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_2 : scoreChunk 0x319b3 2 = 1257226451424074890822091212800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_3 : scoreChunk 0x319b3 3 = -1736656439382807921370183176000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_4 : scoreChunk 0x319b3 4 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_5 : scoreChunk 0x319b3 5 = 967182602100464669822423690400000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_6 : scoreChunk 0x319b3 6 = 1697414577830115161575791340800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_7 : scoreChunk 0x319b3 7 = 272825554808297918017433304000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue96_8 : scoreChunk 0x319b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked96 : compactScore 0x319b3 < 0 := by
  rw [← sumChunks, chunkValue96_0, chunkValue96_1, chunkValue96_2, chunkValue96_3, chunkValue96_4, chunkValue96_5, chunkValue96_6, chunkValue96_7, chunkValue96_8]
  decide +kernel

end Erdos23Certificate85To86Counted
