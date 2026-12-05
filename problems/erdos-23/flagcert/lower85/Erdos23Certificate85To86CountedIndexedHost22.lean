import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK22 : Erdos23Certificate85To86PaddedReplay.valid 0x2084b 0x10101030509e = true := by
  decide +kernel

theorem chunkValue22_0 : scoreChunk 0x2084b 0 = -144067527999853920000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_1 : scoreChunk 0x2084b 1 = -153859947520971384000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_2 : scoreChunk 0x2084b 2 = -13565906017871532149752583040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_3 : scoreChunk 0x2084b 3 = 852774895780028814682498812480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_4 : scoreChunk 0x2084b 4 = -178507780147340789405648351040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_5 : scoreChunk 0x2084b 5 = -189286275861882524878576974720000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_6 : scoreChunk 0x2084b 6 = -174993947981798937670832759760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_7 : scoreChunk 0x2084b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem chunkValue22_8 : scoreChunk 0x2084b 8 = 1364031492513721003619539200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x2084b 0x10101030509e _ paddedOK22]
  decide +kernel

theorem checked22 : compactScore 0x2084b < 0 := by
  rw [← sumChunks, chunkValue22_0, chunkValue22_1, chunkValue22_2, chunkValue22_3, chunkValue22_4, chunkValue22_5, chunkValue22_6, chunkValue22_7, chunkValue22_8]
  decide +kernel

end Erdos23Certificate85To86Counted
