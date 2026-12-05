import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK79 : Erdos23Certificate85To86PaddedReplay.valid 0x24873 0x109210d25496 = true := by
  decide +kernel

theorem chunkValue79_0 : scoreChunk 0x24873 0 = 3739098001172688000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_1 : scoreChunk 0x24873 1 = 175844975764594752000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_2 : scoreChunk 0x24873 2 = -7315120061264512132663104000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_3 : scoreChunk 0x24873 3 = 81950438083458605681239924320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_4 : scoreChunk 0x24873 4 = 31929094809292023097615753200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_5 : scoreChunk 0x24873 5 = -31256163807362424642736276560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_6 : scoreChunk 0x24873 6 = -196916127638680984302120780120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_7 : scoreChunk 0x24873 7 = 4535577246730788171851677740000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem chunkValue79_8 : scoreChunk 0x24873 8 = -62654095688912708101101010800000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79 : compactScore 0x24873 < 0 := by
  rw [← sumChunks, chunkValue79_0, chunkValue79_1, chunkValue79_2, chunkValue79_3, chunkValue79_4, chunkValue79_5, chunkValue79_6, chunkValue79_7, chunkValue79_8]
  decide +kernel

end Erdos23Certificate85To86Counted
