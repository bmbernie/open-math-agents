import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK66 : Erdos23Certificate85To86PaddedReplay.valid 0x40473 0x200818c244b6 = true := by
  decide +kernel

theorem chunkValue66_6 : scoreChunk 0x40473 6 = -18175717339681281631923967680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem chunkValue66_7 : scoreChunk 0x40473 7 = 6069526132525491166610808960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

theorem chunkValue66_8 : scoreChunk 0x40473 8 = 112307442947330482713761776800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x40473 0x200818c244b6 _ paddedOK66]
  decide +kernel

end Erdos23Certificate85To86Counted
