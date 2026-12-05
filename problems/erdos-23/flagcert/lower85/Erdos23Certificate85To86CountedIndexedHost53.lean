import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue53_0 : scoreChunk 0x31b13 0 = -21966295485923712000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_1 : scoreChunk 0x31b13 1 = -428966721131943456000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_2 : scoreChunk 0x31b13 2 = -23778278851390363398564829440000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_3 : scoreChunk 0x31b13 3 = 451094162988454956201412288800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_4 : scoreChunk 0x31b13 4 = 575328691154373060676520548800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_5 : scoreChunk 0x31b13 5 = -646622278150966430920119928800000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_6 : scoreChunk 0x31b13 6 = -98872039132461011292379257600000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_7 : scoreChunk 0x31b13 7 = 193640883947614679768920395360000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue53_8 : scoreChunk 0x31b13 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked53 : compactScore 0x31b13 < 0 := by
  rw [← sumChunks, chunkValue53_0, chunkValue53_1, chunkValue53_2, chunkValue53_3, chunkValue53_4, chunkValue53_5, chunkValue53_6, chunkValue53_7, chunkValue53_8]
  decide +kernel

end Erdos23Certificate85To86Counted
