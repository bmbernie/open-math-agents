import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK15 : Erdos23Certificate85To86PaddedReplay.valid 0xb 0x20408e = true := by
  decide +kernel

theorem chunkValue15_0 : scoreChunk 0xb 0 = -1057791797244982800000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_1 : scoreChunk 0xb 1 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_2 : scoreChunk 0xb 2 = 5233077352088618745738453120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_3 : scoreChunk 0xb 3 = 270919871019519852213226503360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_4 : scoreChunk 0xb 4 = 1520594878617855515133341298000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_5 : scoreChunk 0xb 5 = -408947672201254676304349328640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_6 : scoreChunk 0xb 6 = -330150718485270550308993995520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_7 : scoreChunk 0xb 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem chunkValue15_8 : scoreChunk 0xb 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xb 0x20408e _ paddedOK15]
  decide +kernel

theorem checked15 : compactScore 0xb < 0 := by
  rw [← sumChunks, chunkValue15_0, chunkValue15_1, chunkValue15_2, chunkValue15_3, chunkValue15_4, chunkValue15_5, chunkValue15_6, chunkValue15_7, chunkValue15_8]
  decide +kernel

end Erdos23Certificate85To86Counted
