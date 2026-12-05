import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK59 : Erdos23Certificate85To86PaddedReplay.valid 0x4033 0x8200c24486 = true := by
  decide +kernel

theorem chunkValue59_6 : scoreChunk 0x4033 6 = -483976241242044932081176577640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem chunkValue59_7 : scoreChunk 0x4033 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem chunkValue59_8 : scoreChunk 0x4033 8 = -8551615518068750472101248800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

end Erdos23Certificate85To86Counted
