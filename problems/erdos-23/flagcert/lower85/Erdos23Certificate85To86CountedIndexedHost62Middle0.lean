import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK62 : Erdos23Certificate85To86PaddedReplay.valid 0x73 0x10c24496 = true := by
  decide +kernel

theorem chunkValue62_0 : scoreChunk 0x73 0 = -194147364429106704000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem chunkValue62_1 : scoreChunk 0x73 1 = -309522433328184384000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem chunkValue62_2 : scoreChunk 0x73 2 = 112533495382135925558689979520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem chunkValue62_3 : scoreChunk 0x73 3 = 128841620830980426984228768000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

end Erdos23Certificate85To86Counted
