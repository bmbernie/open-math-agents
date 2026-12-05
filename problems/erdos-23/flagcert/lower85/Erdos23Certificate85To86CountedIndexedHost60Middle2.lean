import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK60 : Erdos23Certificate85To86PaddedReplay.valid 0xc033 0x48200c244c6 = true := by
  decide +kernel

theorem chunkValue60_6 : scoreChunk 0xc033 6 = -214500545854400132764712555280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem chunkValue60_7 : scoreChunk 0xc033 7 = 616052456283070477114567200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem chunkValue60_8 : scoreChunk 0xc033 8 = -3494546063238052724248116000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

end Erdos23Certificate85To86Counted
