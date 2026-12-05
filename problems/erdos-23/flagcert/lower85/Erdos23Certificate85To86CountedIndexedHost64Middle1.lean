import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK64 : Erdos23Certificate85To86PaddedReplay.valid 0x8473 0x40810c244f6 = true := by
  decide +kernel

theorem chunkValue64_4 : scoreChunk 0x8473 4 = 348515991707036137446916349280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem chunkValue64_5 : scoreChunk 0x8473 5 = -203594733939502547228802655440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

end Erdos23Certificate85To86Counted
