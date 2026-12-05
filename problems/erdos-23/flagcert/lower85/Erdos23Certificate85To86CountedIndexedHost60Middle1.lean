import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK60 : Erdos23Certificate85To86PaddedReplay.valid 0xc033 0x48200c244c6 = true := by
  decide +kernel

theorem chunkValue60_4 : scoreChunk 0xc033 4 = 342408195950522216244507162000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem chunkValue60_5 : scoreChunk 0xc033 5 = 3310232690579518768039279920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

end Erdos23Certificate85To86Counted
