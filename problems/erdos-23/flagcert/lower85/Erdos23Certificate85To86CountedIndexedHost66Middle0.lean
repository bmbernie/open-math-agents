import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK66 : Erdos23Certificate85To86PaddedReplay.valid 0x40473 0x200818c244b6 = true := by
  decide +kernel

theorem chunkValue66_0 : scoreChunk 0x40473 0 = 107703555118890192000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem chunkValue66_1 : scoreChunk 0x40473 1 = -34448391063474696000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem chunkValue66_2 : scoreChunk 0x40473 2 = 256553648099749510955985133440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem chunkValue66_3 : scoreChunk 0x40473 3 = -442230368863557579839887953600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

end Erdos23Certificate85To86Counted
