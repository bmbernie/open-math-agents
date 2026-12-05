import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK59 : Erdos23Certificate85To86PaddedReplay.valid 0x4033 0x8200c24486 = true := by
  decide +kernel

theorem chunkValue59_0 : scoreChunk 0x4033 0 = 945125505026930304000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem chunkValue59_1 : scoreChunk 0x4033 1 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem chunkValue59_2 : scoreChunk 0x4033 2 = 453781416829848886312490880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem chunkValue59_3 : scoreChunk 0x4033 3 = -149603425928833628871449779680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

end Erdos23Certificate85To86Counted
