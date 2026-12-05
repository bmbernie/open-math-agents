import Erdos23Certificate85To86PaddedReplay

namespace Erdos23Certificate85To86Counted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK41 : Erdos23Certificate85To86PaddedReplay.valid 0x66113 0x30c24c544486 = true := by
  decide +kernel

theorem chunkValue41_0 : scoreChunk 0x66113 0 = -34924414886560584000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_1 : scoreChunk 0x66113 1 = -537839105214327840000000000000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_2 : scoreChunk 0x66113 2 = 18870924341500085531148151680000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_3 : scoreChunk 0x66113 3 = 20768213194765132876614394560000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_4 : scoreChunk 0x66113 4 = 579350817341607068362175820480000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_5 : scoreChunk 0x66113 5 = -336304304681374484207852410080000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_6 : scoreChunk 0x66113 6 = 246345273300358101531413671920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_7 : scoreChunk 0x66113 7 = 10864284765161305889218500000000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem chunkValue41_8 : scoreChunk 0x66113 8 = 32726205696281988647514985920000 := by
  rw [← Erdos23Certificate85To86PaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41 : compactScore 0x66113 < 0 := by
  rw [← sumChunks, chunkValue41_0, chunkValue41_1, chunkValue41_2, chunkValue41_3, chunkValue41_4, chunkValue41_5, chunkValue41_6, chunkValue41_7, chunkValue41_8]
  decide +kernel

end Erdos23Certificate85To86Counted
