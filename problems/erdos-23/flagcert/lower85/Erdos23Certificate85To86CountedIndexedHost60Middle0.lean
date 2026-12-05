import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK60 : Erdos23Certificate85To86PaddedReplay.valid 0xc033 0x48200c244c6 = true := by
  decide +kernel

theorem chunkValue60_0 : scoreChunk 0xc033 0 = 163459669150445976000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem chunkValue60_1 : scoreChunk 0xc033 1 = -253496319224791104000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem chunkValue60_2 : scoreChunk 0xc033 2 = 65246149550508535177869928320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

theorem chunkValue60_3 : scoreChunk 0xc033 3 = -103691213370400985593195932000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0xc033 0x48200c244c6 _ paddedOK60]
  decide +kernel

end Erdos23Certificate85To86Counted
