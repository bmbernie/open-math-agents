import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK39 : Erdos23Certificate85To86PaddedReplay.valid 0xe113 0x4c2444444c6 = true := by
  decide +kernel

theorem chunkValue39_0 : scoreChunk 0xe113 0 = -36626694201626760000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_1 : scoreChunk 0xe113 1 = 110482398587095920000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_2 : scoreChunk 0xe113 2 = 8855196877586007947418900480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_3 : scoreChunk 0xe113 3 = 104793927673159320399251743680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_4 : scoreChunk 0xe113 4 = 124916080158459419516129409120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_5 : scoreChunk 0xe113 5 = -137281854692977730269928856000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_6 : scoreChunk 0xe113 6 = -127400142140968490604889108800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_7 : scoreChunk 0xe113 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem chunkValue39_8 : scoreChunk 0xe113 8 = -47881197757684138637771621640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xe113 0x4c2444444c6 _ paddedOK39]
  decide +kernel

theorem checked39 : compactScore 0xe113 < 0 := by
  rw [← sumChunks, chunkValue39_0, chunkValue39_1, chunkValue39_2, chunkValue39_3, chunkValue39_4, chunkValue39_5, chunkValue39_6, chunkValue39_7, chunkValue39_8]
  decide +kernel

end Erdos23Certificate85To86Counted
