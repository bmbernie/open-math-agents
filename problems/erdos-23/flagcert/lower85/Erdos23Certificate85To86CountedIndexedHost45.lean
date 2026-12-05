import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK45 : Erdos23Certificate85To86PaddedReplay.valid 0x8713 0x408c24444e6 = true := by
  decide +kernel

theorem chunkValue45_0 : scoreChunk 0x8713 0 = -31812337534424832000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_1 : scoreChunk 0x8713 1 = -324963266058845568000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_2 : scoreChunk 0x8713 2 = -5100850482900387380203610880000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_3 : scoreChunk 0x8713 3 = 578901515329872319354043107680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_4 : scoreChunk 0x8713 4 = -189780226548072328149123930480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_5 : scoreChunk 0x8713 5 = 134510291088785509834447711200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_6 : scoreChunk 0x8713 6 = -186263236137892041543710618400000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_7 : scoreChunk 0x8713 7 = 15811052592681351266835752640000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem chunkValue45_8 : scoreChunk 0x8713 8 = 8554867645071559479042402720000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x8713 0x408c24444e6 _ paddedOK45]
  decide +kernel

theorem checked45 : compactScore 0x8713 < 0 := by
  rw [← sumChunks, chunkValue45_0, chunkValue45_1, chunkValue45_2, chunkValue45_3, chunkValue45_4, chunkValue45_5, chunkValue45_6, chunkValue45_7, chunkValue45_8]
  decide +kernel

end Erdos23Certificate85To86Counted
