import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK29 : Erdos23Certificate85To86PaddedReplay.valid 0x8108b 0x40242028488e = true := by
  decide +kernel

theorem chunkValue29_2 : scoreChunk 0x8108b 2 = 390141342614863177869928320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem chunkValue29_3 : scoreChunk 0x8108b 3 = 8338517382416974783561571040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

end Erdos23Certificate85To86Counted
