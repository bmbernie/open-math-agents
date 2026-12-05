import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK47 : Erdos23Certificate85To86PaddedReplay.valid 0x40713 0x2008ca4444a6 = true := by
  decide +kernel

theorem chunkValue47_0 : scoreChunk 0x40713 0 = -33067962760295232000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_1 : scoreChunk 0x40713 1 = 337894951208544576000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_2 : scoreChunk 0x40713 2 = 1877173197342810283607644800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_3 : scoreChunk 0x40713 3 = 648392835576423881291008177440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_4 : scoreChunk 0x40713 4 = -458657352996030824914432123200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_5 : scoreChunk 0x40713 5 = -358321439177447420446558950240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_6 : scoreChunk 0x40713 6 = -141007798567477509236732098320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_7 : scoreChunk 0x40713 7 = 5432142382580652944609250000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem chunkValue47_8 : scoreChunk 0x40713 8 = -2684533894804489637374098480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40713 0x2008ca4444a6 _ paddedOK47]
  decide +kernel

theorem checked47 : compactScore 0x40713 < 0 := by
  rw [← sumChunks, chunkValue47_0, chunkValue47_1, chunkValue47_2, chunkValue47_3, chunkValue47_4, chunkValue47_5, chunkValue47_6, chunkValue47_7, chunkValue47_8]
  decide +kernel

end Erdos23Certificate85To86Counted
