import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK46 : Erdos23Certificate85To86PaddedReplay.valid 0x10713 0x808c24464a6 = true := by
  decide +kernel

theorem chunkValue46_0 : scoreChunk 0x10713 0 = -68908621614619248000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_1 : scoreChunk 0x10713 1 = -319444304056898328000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_2 : scoreChunk 0x10713 2 = 1877173197342810283607644800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_3 : scoreChunk 0x10713 3 = 455341573028321218734061644000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_4 : scoreChunk 0x10713 4 = -378345486014267915819119530240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_5 : scoreChunk 0x10713 5 = 151405982080277145057061616160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_6 : scoreChunk 0x10713 6 = 204650725382771710101388791000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_7 : scoreChunk 0x10713 7 = -11361287102080367450232555552000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem chunkValue46_8 : scoreChunk 0x10713 8 = -35357991040173777292452366000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46 : compactScore 0x10713 < 0 := by
  rw [← sumChunks, chunkValue46_0, chunkValue46_1, chunkValue46_2, chunkValue46_3, chunkValue46_4, chunkValue46_5, chunkValue46_6, chunkValue46_7, chunkValue46_8]
  decide +kernel

end Erdos23Certificate85To86Counted
