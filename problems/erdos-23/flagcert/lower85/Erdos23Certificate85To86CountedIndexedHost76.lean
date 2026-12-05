import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue76_0 : scoreChunk 0x104073 0 = -10619697963542976000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_1 : scoreChunk 0x104073 1 = 70875070683893784000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_2 : scoreChunk 0x104073 2 = -20579576285515760052581099520000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_3 : scoreChunk 0x104073 3 = -226862454156102459248549909760000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_4 : scoreChunk 0x104073 4 = 13911331832251077377143710720000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_5 : scoreChunk 0x104073 5 = -46330728092701720498307085840000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_6 : scoreChunk 0x104073 6 = 237681496984028313017034719640000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_7 : scoreChunk 0x104073 7 = 1165678188737360470425196020000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue76_8 : scoreChunk 0x104073 8 = -19383535562454393081302239920000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked76 : compactScore 0x104073 < 0 := by
  rw [← sumChunks, chunkValue76_0, chunkValue76_1, chunkValue76_2, chunkValue76_3, chunkValue76_4, chunkValue76_5, chunkValue76_6, chunkValue76_7, chunkValue76_8]
  decide +kernel

end Erdos23Certificate85To86Counted
