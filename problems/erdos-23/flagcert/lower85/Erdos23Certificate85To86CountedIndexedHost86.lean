import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK86 : Erdos23Certificate85To86PaddedReplay.valid 0x105b3 0x80860c66ca6 = true := by
  decide +kernel

theorem chunkValue86_0 : scoreChunk 0x105b3 0 = 14257028942524368000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_1 : scoreChunk 0x105b3 1 = 41295123560286288000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_2 : scoreChunk 0x105b3 2 = 164958065398260396539714384640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_3 : scoreChunk 0x105b3 3 = -96776831352603576817756935360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_4 : scoreChunk 0x105b3 4 = 35339367401207243730632928960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_5 : scoreChunk 0x105b3 5 = -26334170960721666149941661520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_6 : scoreChunk 0x105b3 6 = -141278825735286120492331787220000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_7 : scoreChunk 0x105b3 7 = 8398111107935684673802202400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem chunkValue86_8 : scoreChunk 0x105b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x105b3 0x80860c66ca6 _ paddedOK86]
  decide +kernel

theorem checked86 : compactScore 0x105b3 < 0 := by
  rw [← sumChunks, chunkValue86_0, chunkValue86_1, chunkValue86_2, chunkValue86_3, chunkValue86_4, chunkValue86_5, chunkValue86_6, chunkValue86_7, chunkValue86_8]
  decide +kernel

end Erdos23Certificate85To86Counted
