import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK21 : Erdos23Certificate85To86PaddedReplay.valid 0x1084b 0x8101020709e = true := by
  decide +kernel

theorem chunkValue21_0 : scoreChunk 0x1084b 0 = 844185608847027216000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_1 : scoreChunk 0x1084b 1 = 87002631637796952000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_2 : scoreChunk 0x1084b 2 = -20543929698114729813563838720000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_3 : scoreChunk 0x1084b 3 = -1108779874148833717333982703840000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_4 : scoreChunk 0x1084b 4 = -160992700614936361318066310160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_5 : scoreChunk 0x1084b 5 = 612984064572435071874834796320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_6 : scoreChunk 0x1084b 6 = -253998306947184031336105829520000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_7 : scoreChunk 0x1084b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem chunkValue21_8 : scoreChunk 0x1084b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1084b 0x8101020709e _ paddedOK21]
  decide +kernel

theorem checked21 : compactScore 0x1084b < 0 := by
  rw [← sumChunks, chunkValue21_0, chunkValue21_1, chunkValue21_2, chunkValue21_3, chunkValue21_4, chunkValue21_5, chunkValue21_6, chunkValue21_7, chunkValue21_8]
  decide +kernel

end Erdos23Certificate85To86Counted
