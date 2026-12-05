import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK63 : Erdos23Certificate85To86PaddedReplay.valid 0x473 0x810c244b6 = true := by
  decide +kernel

theorem chunkValue63_6 : scoreChunk 0x473 6 = 332904260790894612913618823760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem chunkValue63_7 : scoreChunk 0x473 7 = 12909232052696006191626960960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem chunkValue63_8 : scoreChunk 0x473 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

end Erdos23Certificate85To86Counted
