import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK89 : Erdos23Certificate85To86PaddedReplay.valid 0x9b3 0x1060c65c86 = true := by
  decide +kernel

theorem chunkValue89_0 : scoreChunk 0x9b3 0 = 127572581158534512000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_1 : scoreChunk 0x9b3 1 = -149137791304354776000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_2 : scoreChunk 0x9b3 2 = 492884554316104417292173877760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_3 : scoreChunk 0x9b3 3 = -410311056560828498696550504960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_4 : scoreChunk 0x9b3 4 = -231249034233378075623670506160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_5 : scoreChunk 0x9b3 5 = -211935717773862209654766790320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_6 : scoreChunk 0x9b3 6 = 365903678337876278043779980260000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_7 : scoreChunk 0x9b3 7 = 16130750195607157195416971640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem chunkValue89_8 : scoreChunk 0x9b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x9b3 0x1060c65c86 _ paddedOK89]
  decide +kernel

theorem checked89 : compactScore 0x9b3 < 0 := by
  rw [← sumChunks, chunkValue89_0, chunkValue89_1, chunkValue89_2, chunkValue89_3, chunkValue89_4, chunkValue89_5, chunkValue89_6, chunkValue89_7, chunkValue89_8]
  decide +kernel

end Erdos23Certificate85To86Counted
