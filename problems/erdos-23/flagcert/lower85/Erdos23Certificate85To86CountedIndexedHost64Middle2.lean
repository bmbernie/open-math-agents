import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK64 : Erdos23Certificate85To86PaddedReplay.valid 0x8473 0x40810c244f6 = true := by
  decide +kernel

theorem chunkValue64_6 : scoreChunk 0x8473 6 = 479811898752178628903942561040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem chunkValue64_7 : scoreChunk 0x8473 7 = 146796711467371583933686140000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem chunkValue64_8 : scoreChunk 0x8473 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

end Erdos23Certificate85To86Counted
