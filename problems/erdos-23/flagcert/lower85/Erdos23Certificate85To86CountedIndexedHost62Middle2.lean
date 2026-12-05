import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK62 : Erdos23Certificate85To86PaddedReplay.valid 0x73 0x10c24496 = true := by
  decide +kernel

theorem chunkValue62_6 : scoreChunk 0x73 6 = 70736218786883939058080859240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem chunkValue62_7 : scoreChunk 0x73 7 = 616052456283070477114567200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem chunkValue62_8 : scoreChunk 0x73 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

end Erdos23Certificate85To86Counted
