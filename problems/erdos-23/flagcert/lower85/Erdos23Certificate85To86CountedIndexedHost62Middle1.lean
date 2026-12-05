import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK62 : Erdos23Certificate85To86PaddedReplay.valid 0x73 0x10c24496 = true := by
  decide +kernel

theorem chunkValue62_4 : scoreChunk 0x73 4 = 154554164213289274929326111280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem chunkValue62_5 : scoreChunk 0x73 5 = 36245996449905009026633275440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

end Erdos23Certificate85To86Counted
