import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue99_0 : scoreChunk 0xa5b3 0 = -5696676939292416000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_1 : scoreChunk 0xa5b3 1 = 456701634229834224000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_2 : scoreChunk 0xa5b3 2 = 79929598900071004601435170560000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_3 : scoreChunk 0xa5b3 3 = 291035501882438888412928823040000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_4 : scoreChunk 0xa5b3 4 = -423975690328954161823642047600000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_5 : scoreChunk 0xa5b3 5 = -108076236238916911147317125760000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_6 : scoreChunk 0xa5b3 6 = -165484321414481226033790650660000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_7 : scoreChunk 0xa5b3 7 = -124576274660660966439359078400000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue99_8 : scoreChunk 0xa5b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked99 : compactScore 0xa5b3 < 0 := by
  rw [← sumChunks, chunkValue99_0, chunkValue99_1, chunkValue99_2, chunkValue99_3, chunkValue99_4, chunkValue99_5, chunkValue99_6, chunkValue99_7, chunkValue99_8]
  decide +kernel

end Erdos23Certificate85To86Counted
