import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK61 : Erdos23Certificate85To86PaddedReplay.valid 0x84033 0x408600c24486 = true := by
  decide +kernel

theorem chunkValue61_6 : scoreChunk 0x84033 6 = 676159944169574565527559837720000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem chunkValue61_7 : scoreChunk 0x84033 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem chunkValue61_8 : scoreChunk 0x84033 8 = -48386232417788692179315393600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

end Erdos23Certificate85To86Counted
