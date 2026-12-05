import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK64 : Erdos23Certificate85To86PaddedReplay.valid 0x8473 0x40810c244f6 = true := by
  decide +kernel

theorem chunkValue64_0 : scoreChunk 0x8473 0 = -189348289481026368000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem chunkValue64_1 : scoreChunk 0x8473 1 = -145725628736845080000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem chunkValue64_2 : scoreChunk 0x8473 2 = 227130823569382155628362622080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

theorem chunkValue64_3 : scoreChunk 0x8473 3 = -663729106294598716220158205280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8473 0x40810c244f6 _ paddedOK64]
  decide +kernel

end Erdos23Certificate85To86Counted
