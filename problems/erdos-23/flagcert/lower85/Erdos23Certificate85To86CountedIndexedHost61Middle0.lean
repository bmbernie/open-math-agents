import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK61 : Erdos23Certificate85To86PaddedReplay.valid 0x84033 0x408600c24486 = true := by
  decide +kernel

theorem chunkValue61_0 : scoreChunk 0x84033 0 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem chunkValue61_1 : scoreChunk 0x84033 1 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem chunkValue61_2 : scoreChunk 0x84033 2 = 7368165022858060841681184000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem chunkValue61_3 : scoreChunk 0x84033 3 = -104069233020294832851795769920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

end Erdos23Certificate85To86Counted
