import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK65 : Erdos23Certificate85To86PaddedReplay.valid 0x10473 0x80810c264b6 = true := by
  decide +kernel

theorem chunkValue65_0 : scoreChunk 0x10473 0 = -30267766753042896000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem chunkValue65_1 : scoreChunk 0x10473 1 = 67020983454026448000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem chunkValue65_2 : scoreChunk 0x10473 2 = 241086870929868550955985133440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

theorem chunkValue65_3 : scoreChunk 0x10473 3 = -282352289533375518986599224000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x10473 0x80810c264b6 _ paddedOK65]
  decide +kernel

end Erdos23Certificate85To86Counted
