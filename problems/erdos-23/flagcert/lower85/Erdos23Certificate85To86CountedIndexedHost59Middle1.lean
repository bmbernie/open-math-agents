import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK59 : Erdos23Certificate85To86PaddedReplay.valid 0x4033 0x8200c24486 = true := by
  decide +kernel

theorem chunkValue59_4 : scoreChunk 0x4033 4 = 45884249512968603202410399840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

theorem chunkValue59_5 : scoreChunk 0x4033 5 = -349474602618594096667822592640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x4033 0x8200c24486 _ paddedOK59]
  decide +kernel

end Erdos23Certificate85To86Counted
