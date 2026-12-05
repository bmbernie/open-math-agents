import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue10_0 : scoreChunk 0x861 0 = 88260863773060440000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_1 : scoreChunk 0x861 1 = 554353433830810152000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_2 : scoreChunk 0x861 2 = 9046117100230965072746588160000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_3 : scoreChunk 0x861 3 = 13163149088829033438839808960000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_4 : scoreChunk 0x861 4 = -224027604483465504189337642080000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_5 : scoreChunk 0x861 5 = -226743167658299881603167347040000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_6 : scoreChunk 0x861 6 = -209979100913892664648626957240000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_7 : scoreChunk 0x861 7 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue10_8 : scoreChunk 0x861 8 = -4215985094055943997502714000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked10 : compactScore 0x861 < 0 := by
  rw [← sumChunks, chunkValue10_0, chunkValue10_1, chunkValue10_2, chunkValue10_3, chunkValue10_4, chunkValue10_5, chunkValue10_6, chunkValue10_7, chunkValue10_8]
  decide +kernel

end Erdos23Certificate85To86Counted
