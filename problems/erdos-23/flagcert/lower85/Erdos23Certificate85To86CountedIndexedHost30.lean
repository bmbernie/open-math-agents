import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK30 : Erdos23Certificate85To86PaddedReplay.valid 0x408b 0x822020488e = true := by
  decide +kernel

theorem chunkValue30_0 : scoreChunk 0x408b 0 = -41911387998191712000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_1 : scoreChunk 0x408b 1 = -104176473779696472000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_2 : scoreChunk 0x408b 2 = -6524242263413348777498764800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_3 : scoreChunk 0x408b 3 = -32659290650799426951147666240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_4 : scoreChunk 0x408b 4 = 26404283857728503270990920320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_5 : scoreChunk 0x408b 5 = -2269578801249377295033787200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_6 : scoreChunk 0x408b 6 = 144980911514860312789939188840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_7 : scoreChunk 0x408b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem chunkValue30_8 : scoreChunk 0x408b 8 = 16013609311476659901518198160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x408b 0x822020488e _ paddedOK30]
  decide +kernel

theorem checked30 : compactScore 0x408b < 0 := by
  rw [← sumChunks, chunkValue30_0, chunkValue30_1, chunkValue30_2, chunkValue30_3, chunkValue30_4, chunkValue30_5, chunkValue30_6, chunkValue30_7, chunkValue30_8]
  decide +kernel

end Erdos23Certificate85To86Counted
