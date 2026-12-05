import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK65 : Erdos23Certificate85To86PaddedReplay.valid 0x10473 0x80810c264b6 = true := by
  decide +kernel

theorem chunkValue65_6 : scoreChunk 0x10473 6 = 51886242243848015151091426560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem chunkValue65_7 : scoreChunk 0x10473 7 = -32027472264946549289609319840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem chunkValue65_8 : scoreChunk 0x10473 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

end Erdos23Certificate85To86Counted
