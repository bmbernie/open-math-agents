import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK66 : Erdos23Certificate85To86PaddedReplay.valid 0x40473 0x200818c244b6 = true := by
  decide +kernel

theorem chunkValue66_4 : scoreChunk 0x40473 4 = -107068479736678795101937705920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem chunkValue66_5 : scoreChunk 0x40473 5 = 119146763418874637421555019440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

end Erdos23Certificate85To86Counted
