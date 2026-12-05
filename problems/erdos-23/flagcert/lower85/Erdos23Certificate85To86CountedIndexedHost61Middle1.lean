import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK61 : Erdos23Certificate85To86PaddedReplay.valid 0x84033 0x408600c24486 = true := by
  decide +kernel

theorem chunkValue61_4 : scoreChunk 0x84033 4 = -275109547404178419034842432000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

theorem chunkValue61_5 : scoreChunk 0x84033 5 = -256105380331503193382195340960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84033 0x408600c24486 _ paddedOK61]
  decide +kernel

end Erdos23Certificate85To86Counted
