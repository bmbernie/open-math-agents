import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK40 : Erdos23Certificate85To86PaddedReplay.valid 0x36113 0x18c244546486 = true := by
  decide +kernel

theorem chunkValue40_0 : scoreChunk 0x36113 0 = 12186412570398528000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_1 : scoreChunk 0x36113 1 = -33072589888973712000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_2 : scoreChunk 0x36113 2 = -73912413027884730468851848320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_3 : scoreChunk 0x36113 3 = 554729628737336319426220205760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_4 : scoreChunk 0x36113 4 = -473450489314255827667199712960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_5 : scoreChunk 0x36113 5 = -282288945701408134764166103520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_6 : scoreChunk 0x36113 6 = 323715121881751623692526248160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_7 : scoreChunk 0x36113 7 = 857345877128091795673438440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem chunkValue40_8 : scoreChunk 0x36113 8 = -28906588848428192165796821520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x36113 0x18c244546486 _ paddedOK40]
  decide +kernel

theorem checked40 : compactScore 0x36113 < 0 := by
  rw [← sumChunks, chunkValue40_0, chunkValue40_1, chunkValue40_2, chunkValue40_3, chunkValue40_4, chunkValue40_5, chunkValue40_6, chunkValue40_7, chunkValue40_8]
  decide +kernel

end Erdos23Certificate85To86Counted
