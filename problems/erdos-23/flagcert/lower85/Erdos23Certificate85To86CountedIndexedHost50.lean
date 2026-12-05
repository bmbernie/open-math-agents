import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK50 : Erdos23Certificate85To86PaddedReplay.valid 0x1b13 0x30c24c5486 = true := by
  decide +kernel

theorem chunkValue50_0 : scoreChunk 0x1b13 0 = 170592416462115648000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_1 : scoreChunk 0x1b13 1 = 800857728040814136000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_2 : scoreChunk 0x1b13 2 = 163676312912441036619796389120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_3 : scoreChunk 0x1b13 3 = -354414846612841537568604118560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_4 : scoreChunk 0x1b13 4 = -317387807907573749066303093280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_5 : scoreChunk 0x1b13 5 = -515066663541562646697801858240000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_6 : scoreChunk 0x1b13 6 = 47188169500323598400621518320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_7 : scoreChunk 0x1b13 7 = 4412464006954607726811669288000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem chunkValue50_8 : scoreChunk 0x1b13 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1b13 0x30c24c5486 _ paddedOK50]
  decide +kernel

theorem checked50 : compactScore 0x1b13 < 0 := by
  rw [← sumChunks, chunkValue50_0, chunkValue50_1, chunkValue50_2, chunkValue50_3, chunkValue50_4, chunkValue50_5, chunkValue50_6, chunkValue50_7, chunkValue50_8]
  decide +kernel

end Erdos23Certificate85To86Counted
