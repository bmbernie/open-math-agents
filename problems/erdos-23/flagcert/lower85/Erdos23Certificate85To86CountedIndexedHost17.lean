import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK17 : Erdos23Certificate85To86PaddedReplay.valid 0x44b 0x8102040be = true := by
  decide +kernel

theorem chunkValue17_0 : scoreChunk 0x44b 0 = -1313906107937667552000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_1 : scoreChunk 0x44b 1 = 507144064792309560000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_2 : scoreChunk 0x44b 2 = -41414360664629337096555043200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_3 : scoreChunk 0x44b 3 = 569340518320569138687011714400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_4 : scoreChunk 0x44b 4 = 1503245411438201113962850401600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_5 : scoreChunk 0x44b 5 = -485097060821363872256823386400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_6 : scoreChunk 0x44b 6 = -739454993514526620443955242400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_7 : scoreChunk 0x44b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem chunkValue17_8 : scoreChunk 0x44b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x44b 0x8102040be _ paddedOK17]
  decide +kernel

theorem checked17 : compactScore 0x44b < 0 := by
  rw [← sumChunks, chunkValue17_0, chunkValue17_1, chunkValue17_2, chunkValue17_3, chunkValue17_4, chunkValue17_5, chunkValue17_6, chunkValue17_7, chunkValue17_8]
  decide +kernel

end Erdos23Certificate85To86Counted
