import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK88 : Erdos23Certificate85To86PaddedReplay.valid 0x1005b3 0x820860c64ca6 = true := by
  decide +kernel

theorem chunkValue88_0 : scoreChunk 0x1005b3 0 = -21602845706504832000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_1 : scoreChunk 0x1005b3 1 = 363225097431770112000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_2 : scoreChunk 0x1005b3 2 = -201559275712010944132663104000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_3 : scoreChunk 0x1005b3 3 = -260739124194733951668746312160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_4 : scoreChunk 0x1005b3 4 = 94450977732017324536231473360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_5 : scoreChunk 0x1005b3 5 = 186544359738011138404008061440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_6 : scoreChunk 0x1005b3 6 = -73357842976544471636939755800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_7 : scoreChunk 0x1005b3 7 = -16976684695013419775849382240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem chunkValue88_8 : scoreChunk 0x1005b3 8 = -70127120218422698954397262080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1005b3 0x820860c64ca6 _ paddedOK88]
  decide +kernel

theorem checked88 : compactScore 0x1005b3 < 0 := by
  rw [← sumChunks, chunkValue88_0, chunkValue88_1, chunkValue88_2, chunkValue88_3, chunkValue88_4, chunkValue88_5, chunkValue88_6, chunkValue88_7, chunkValue88_8]
  decide +kernel

end Erdos23Certificate85To86Counted
