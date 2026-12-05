import Erdos23Certificate85To86PackedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem chunkValue51_0 : scoreChunk 0x9b13 0 = -34924414886560584000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_1 : scoreChunk 0x9b13 1 = -505242217349593416000000000000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_2 : scoreChunk 0x9b13 2 = 162231713008248463867336896000000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_3 : scoreChunk 0x9b13 3 = 446110128184142230359051805920000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_4 : scoreChunk 0x9b13 4 = -107466043399614577548262521360000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_5 : scoreChunk 0x9b13 5 = 35740951962824665963627285680000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_6 : scoreChunk 0x9b13 6 = 27747807819640566056931045360000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_7 : scoreChunk 0x9b13 7 = -18055719920590796944894185792000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem chunkValue51_8 : scoreChunk 0x9b13 8 = -6284447894540424571945622640000 := by
  rw [← Erdos23Certificate85To86PackedReplay.indexedChunk_eq]
  decide +kernel

theorem checked51 : compactScore 0x9b13 < 0 := by
  rw [← sumChunks, chunkValue51_0, chunkValue51_1, chunkValue51_2, chunkValue51_3, chunkValue51_4, chunkValue51_5, chunkValue51_6, chunkValue51_7, chunkValue51_8]
  decide +kernel

end Erdos23Certificate85To86Counted
