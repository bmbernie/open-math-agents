import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK70 : Erdos23Certificate85To86PaddedReplay.valid 0x20873 0x101010d25496 = true := by
  decide +kernel

theorem chunkValue70_0 : scoreChunk 0x20873 0 = -44085548399613336000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_1 : scoreChunk 0x20873 1 = -292567147478298000000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_2 : scoreChunk 0x20873 2 = 255798283195052228619796389120000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_3 : scoreChunk 0x20873 3 = -71967313983261678956573639040000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_4 : scoreChunk 0x20873 4 = 100162379196378154529242150320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_5 : scoreChunk 0x20873 5 = 157655481069787061778356884560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_6 : scoreChunk 0x20873 6 = -107499949817696133303595392480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_7 : scoreChunk 0x20873 7 = 12079035970893906438830313600000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem chunkValue70_8 : scoreChunk 0x20873 8 = -9717327210306012095494773000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x20873 0x101010d25496 _ paddedOK70]
  decide +kernel

theorem checked70 : compactScore 0x20873 < 0 := by
  rw [← sumChunks, chunkValue70_0, chunkValue70_1, chunkValue70_2, chunkValue70_3, chunkValue70_4, chunkValue70_5, chunkValue70_6, chunkValue70_7, chunkValue70_8]
  decide +kernel

end Erdos23Certificate85To86Counted
