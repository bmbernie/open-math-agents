import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK34 : Erdos23Certificate85To86PaddedReplay.valid 0x113 0x40444486 = true := by
  decide +kernel

theorem chunkValue34_0 : scoreChunk 0x113 0 = -226889567845839360000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_1 : scoreChunk 0x113 1 = -229977905927693616000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_2 : scoreChunk 0x113 2 = 2068093419987767408935332480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_3 : scoreChunk 0x113 3 = -198474803260366597469584168320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_4 : scoreChunk 0x113 4 = 357139384096569332957014599360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_5 : scoreChunk 0x113 5 = 96820770782699659024050173760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_6 : scoreChunk 0x113 6 = 170130348379965520416932702640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_7 : scoreChunk 0x113 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem chunkValue34_8 : scoreChunk 0x113 8 = 29041504622937615726863668800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x113 0x40444486 _ paddedOK34]
  decide +kernel

theorem checked34 : compactScore 0x113 < 0 := by
  rw [← sumChunks, chunkValue34_0, chunkValue34_1, chunkValue34_2, chunkValue34_3, chunkValue34_4, chunkValue34_5, chunkValue34_6, chunkValue34_7, chunkValue34_8]
  decide +kernel

end Erdos23Certificate85To86Counted
