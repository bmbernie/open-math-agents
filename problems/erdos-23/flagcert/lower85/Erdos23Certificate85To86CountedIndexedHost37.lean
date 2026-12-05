import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK37 : Erdos23Certificate85To86PaddedReplay.valid 0x182113 0xc24444444486 = true := by
  decide +kernel

theorem chunkValue37_0 : scoreChunk 0x182113 0 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_1 : scoreChunk 0x182113 1 = -1552735245604540536000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_2 : scoreChunk 0x182113 2 = 15833220557829205611230156160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_3 : scoreChunk 0x182113 3 = -194767755010258270844215064160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_4 : scoreChunk 0x182113 4 = 676307743149347856067107510000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_5 : scoreChunk 0x182113 5 = 129188597550384510549378031680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_6 : scoreChunk 0x182113 6 = 858983599310055435259655396400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_7 : scoreChunk 0x182113 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem chunkValue37_8 : scoreChunk 0x182113 8 = 67047086193055788652645982400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x182113 0xc24444444486 _ paddedOK37]
  decide +kernel

theorem checked37 : compactScore 0x182113 < 0 := by
  rw [← sumChunks, chunkValue37_0, chunkValue37_1, chunkValue37_2, chunkValue37_3, chunkValue37_4, chunkValue37_5, chunkValue37_6, chunkValue37_7, chunkValue37_8]
  decide +kernel

end Erdos23Certificate85To86Counted
