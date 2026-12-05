import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK20 : Erdos23Certificate85To86PaddedReplay.valid 0x84b 0x101020509e = true := by
  decide +kernel

theorem chunkValue20_0 : scoreChunk 0x84b 0 = -174359265040876608000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_1 : scoreChunk 0x84b 1 = -163348831465608096000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_2 : scoreChunk 0x84b 2 = -20480289623899744105121276160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_3 : scoreChunk 0x84b 3 = -147313107537710876097526824480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_4 : scoreChunk 0x84b 4 = 99090177561213239696236381440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_5 : scoreChunk 0x84b 5 = 107633200082304048369702297120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_6 : scoreChunk 0x84b 6 = 298635712833662957894045390640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_7 : scoreChunk 0x84b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem chunkValue20_8 : scoreChunk 0x84b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x84b 0x101020509e _ paddedOK20]
  decide +kernel

theorem checked20 : compactScore 0x84b < 0 := by
  rw [← sumChunks, chunkValue20_0, chunkValue20_1, chunkValue20_2, chunkValue20_3, chunkValue20_4, chunkValue20_5, chunkValue20_6, chunkValue20_7, chunkValue20_8]
  decide +kernel

end Erdos23Certificate85To86Counted
