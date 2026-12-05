import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK48 : Erdos23Certificate85To86PaddedReplay.valid 0x100713 0x8208c24444a6 = true := by
  decide +kernel

theorem chunkValue48_0 : scoreChunk 0x100713 0 = -71681311611406728000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_1 : scoreChunk 0x100713 1 = -510915656347333776000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_2 : scoreChunk 0x100713 2 = 8855196877586007947418900480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_3 : scoreChunk 0x100713 3 = 293609885070315473598470938560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_4 : scoreChunk 0x100713 4 = 157540521695598522772805273760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_5 : scoreChunk 0x100713 5 = 7234447732878150746151553440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_6 : scoreChunk 0x100713 6 = 102612432981842309403805093320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_7 : scoreChunk 0x100713 7 = 395276314817033781670893816000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem chunkValue48_8 : scoreChunk 0x100713 8 = 12206956906951199930654631360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x100713 0x8208c24444a6 _ paddedOK48]
  decide +kernel

theorem checked48 : compactScore 0x100713 < 0 := by
  rw [← sumChunks, chunkValue48_0, chunkValue48_1, chunkValue48_2, chunkValue48_3, chunkValue48_4, chunkValue48_5, chunkValue48_6, chunkValue48_7, chunkValue48_8]
  decide +kernel

end Erdos23Certificate85To86Counted
