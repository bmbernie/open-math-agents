import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue14_0 : scoreChunk 0x3 0 = 975166257936800160000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_1 : scoreChunk 0x3 1 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_2 : scoreChunk 0x3 2 = 30882804253861995888155619840000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_3 : scoreChunk 0x3 3 = -209006646092989714940271618240000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_4 : scoreChunk 0x3 4 = -468673733744114247195893323200000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_5 : scoreChunk 0x3 5 = -176494740294042729066893283360000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_6 : scoreChunk 0x3 6 = -152016228753470407849193526240000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_7 : scoreChunk 0x3 7 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue14_8 : scoreChunk 0x3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked14 : compactScore 0x3 < 0 := by
  rw [← sumChunks, chunkValue14_0, chunkValue14_1, chunkValue14_2, chunkValue14_3, chunkValue14_4, chunkValue14_5, chunkValue14_6, chunkValue14_7, chunkValue14_8]
  decide +kernel

end Erdos23Certificate85To86Counted
