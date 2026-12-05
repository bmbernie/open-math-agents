import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK33 : Erdos23Certificate85To86PaddedReplay.valid 0x13 0x404486 = true := by
  decide +kernel

theorem chunkValue33_0 : scoreChunk 0x13 0 = 422128036316181888000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_1 : scoreChunk 0x13 1 = -241105592840594328000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_2 : scoreChunk 0x13 2 = 12211101032331816409549708800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_3 : scoreChunk 0x13 3 = 7022706473225841205790172960000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_4 : scoreChunk 0x13 4 = -61609369381768044188433385920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_5 : scoreChunk 0x13 5 = -256370838808769025855403428000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_6 : scoreChunk 0x13 6 = 117581635443394284574765177440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_7 : scoreChunk 0x13 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem chunkValue33_8 : scoreChunk 0x13 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x13 0x404486 _ paddedOK33]
  decide +kernel

theorem checked33 : compactScore 0x13 < 0 := by
  rw [← sumChunks, chunkValue33_0, chunkValue33_1, chunkValue33_2, chunkValue33_3, chunkValue33_4, chunkValue33_5, chunkValue33_6, chunkValue33_7, chunkValue33_8]
  decide +kernel

end Erdos23Certificate85To86Counted
