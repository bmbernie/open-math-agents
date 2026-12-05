import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK63 : Erdos23Certificate85To86PaddedReplay.valid 0x473 0x810c244b6 = true := by
  decide +kernel

theorem chunkValue63_4 : scoreChunk 0x473 4 = 17878932033784801503319635840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

theorem chunkValue63_5 : scoreChunk 0x473 5 = 179341106649602521605331664160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x473 0x810c244b6 _ paddedOK63]
  decide +kernel

end Erdos23Certificate85To86Counted
