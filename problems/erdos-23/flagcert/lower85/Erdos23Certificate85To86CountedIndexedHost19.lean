import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK19 : Erdos23Certificate85To86PaddedReplay.valid 0x1044b 0x808102060be = true := by
  decide +kernel

theorem chunkValue19_0 : scoreChunk 0x1044b 0 = -113787883820750832000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_1 : scoreChunk 0x1044b 1 = 175341894417015480000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_2 : scoreChunk 0x1044b 2 = -34499977058601125141186350080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_3 : scoreChunk 0x1044b 3 = -471051799610276946384497180160000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_4 : scoreChunk 0x1044b 4 = -64405707537271867078023724320000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_5 : scoreChunk 0x1044b 5 = 82100173409876193870539989440000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_6 : scoreChunk 0x1044b 6 = 426160876007731099534855063200000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_7 : scoreChunk 0x1044b 7 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem chunkValue19_8 : scoreChunk 0x1044b 8 = 0 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x1044b 0x808102060be _ paddedOK19]
  decide +kernel

theorem checked19 : compactScore 0x1044b < 0 := by
  rw [← sumChunks, chunkValue19_0, chunkValue19_1, chunkValue19_2, chunkValue19_3, chunkValue19_4, chunkValue19_5, chunkValue19_6, chunkValue19_7, chunkValue19_8]
  decide +kernel

end Erdos23Certificate85To86Counted
