import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK29 : Erdos23Certificate85To86PaddedReplay.valid 0x8108b 0x40242028488e = true := by
  decide +kernel

theorem chunkValue29_4 : scoreChunk 0x8108b 4 = -161871577497974097552032831520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

theorem chunkValue29_5 : scoreChunk 0x8108b 5 = 67718165327721043443474788160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8108b 0x40242028488e _ paddedOK29]
  decide +kernel

end Erdos23Certificate85To86Counted
