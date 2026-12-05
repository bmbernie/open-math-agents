import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK42 : Erdos23Certificate85To86PaddedReplay.valid 0x313 0xc2444486 = true := by
  decide +kernel

theorem chunkValue42_0 : scoreChunk 0x313 0 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_1 : scoreChunk 0x313 1 = -655414018127613360000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_2 : scoreChunk 0x313 2 = -6524242263413348777498764800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_3 : scoreChunk 0x313 3 = -317781409821906735028781503200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_4 : scoreChunk 0x313 4 = -240979312488576970786340016000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_5 : scoreChunk 0x313 5 = 688618264782822927601912617600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_6 : scoreChunk 0x313 6 = 531938428421359140503879634000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_7 : scoreChunk 0x313 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem chunkValue42_8 : scoreChunk 0x313 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42 : compactScore 0x313 < 0 := by
  rw [← sumChunks, chunkValue42_0, chunkValue42_1, chunkValue42_2, chunkValue42_3, chunkValue42_4, chunkValue42_5, chunkValue42_6, chunkValue42_7, chunkValue42_8]
  decide +kernel

end Erdos23Certificate85To86Counted
