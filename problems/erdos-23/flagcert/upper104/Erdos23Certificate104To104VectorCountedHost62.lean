import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK62 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x73 0x10c24496 = true := by
  decide +kernel

theorem checked62_0 : scoreChunk 0x73 0 = 201038477710593600000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem checked62_1 : scoreChunk 0x73 1 = -561475958507776499993867476800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem checked62_2 : scoreChunk 0x73 2 = -279419027729936246735651006400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem checked62_3 : scoreChunk 0x73 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem checked62_4 : scoreChunk 0x73 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem checked62_5 : scoreChunk 0x73 5 = 893028374149703950129186723200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem checked62_6 : scoreChunk 0x73 6 = -253182618742380861026334441600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x73 0x10c24496 _ paddedOK62]
  decide +kernel

theorem checked62 : computedScore 0x73 < 0 := by
  rw [← sumChunks, checked62_0, checked62_1, checked62_2, checked62_3, checked62_4, checked62_5, checked62_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
