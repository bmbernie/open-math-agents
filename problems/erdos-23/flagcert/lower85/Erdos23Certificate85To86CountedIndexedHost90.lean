import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK90 : Erdos23Certificate85To86PaddedReplay.valid 0x109b3 0x81060c67c86 = true := by
  decide +kernel

theorem chunkValue90_0 : scoreChunk 0x109b3 0 = 41790624681982176000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_1 : scoreChunk 0x109b3 1 = -456058504669272120000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_2 : scoreChunk 0x109b3 2 = 630602352120635993212091873280000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_3 : scoreChunk 0x109b3 3 = -849187479113877108094946955360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_4 : scoreChunk 0x109b3 4 = -418096082894496868385436916080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_5 : scoreChunk 0x109b3 5 = 689747193598398294478974291360000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_6 : scoreChunk 0x109b3 6 = 72772747419936773045418341760000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_7 : scoreChunk 0x109b3 7 = 288287042053451728042775499480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem chunkValue90_8 : scoreChunk 0x109b3 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x109b3 0x81060c67c86 _ paddedOK90]
  decide +kernel

theorem checked90 : compactScore 0x109b3 < 0 := by
  rw [← sumChunks, chunkValue90_0, chunkValue90_1, chunkValue90_2, chunkValue90_3, chunkValue90_4, chunkValue90_5, chunkValue90_6, chunkValue90_7, chunkValue90_8]
  decide +kernel

end Erdos23Certificate85To86Counted
