import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK29 : Erdos23Certificate85To86PaddedReplay.valid 0x8108b 0x40242028488e = true := by
  decide +kernel

theorem chunkValue29_6 : scoreChunk 0x8108b 6 = -44922882115534601567909418360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem chunkValue29_7 : scoreChunk 0x8108b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

end Erdos23Certificate85To86Counted
