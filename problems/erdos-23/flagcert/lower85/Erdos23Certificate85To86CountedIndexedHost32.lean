import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK32 : Erdos23Certificate85To86PaddedReplay.valid 0x10408b 0x82822020488e = true := by
  decide +kernel

theorem chunkValue32_0 : scoreChunk 0x10408b 0 = -40524014937166992000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_1 : scoreChunk 0x10408b 1 = -296335892976575760000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_2 : scoreChunk 0x10408b 2 = 390141342614863177869928320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_3 : scoreChunk 0x10408b 3 = 339439248839060060713565669280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_4 : scoreChunk 0x10408b 4 = 117720583502581249159721043600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_5 : scoreChunk 0x10408b 5 = -78612192292208895890774043840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_6 : scoreChunk 0x10408b 6 = -31470025241488702094376519600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_7 : scoreChunk 0x10408b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem chunkValue32_8 : scoreChunk 0x10408b 8 = -10749980628483950538467742960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10408b 0x82822020488e _ paddedOK32]
  decide +kernel

theorem checked32 : compactScore 0x10408b < 0 := by
  rw [← sumChunks, chunkValue32_0, chunkValue32_1, chunkValue32_2, chunkValue32_3, chunkValue32_4, chunkValue32_5, chunkValue32_6, chunkValue32_7, chunkValue32_8]
  decide +kernel

end Erdos23Certificate85To86Counted
