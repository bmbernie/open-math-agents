import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK98 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x25b3 0x4864c64ca6 = true := by
  decide +kernel

theorem checked98_0 : scoreChunk 0x25b3 0 = -204419846558543616000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x25b3 0x4864c64ca6 _ paddedOK98]
  decide +kernel

theorem checked98_1 : scoreChunk 0x25b3 1 = 721566921308868269670176064000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x25b3 0x4864c64ca6 _ paddedOK98]
  decide +kernel

theorem checked98_2 : scoreChunk 0x25b3 2 = -1590251968826660820305578060800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x25b3 0x4864c64ca6 _ paddedOK98]
  decide +kernel

theorem checked98_3 : scoreChunk 0x25b3 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x25b3 0x4864c64ca6 _ paddedOK98]
  decide +kernel

theorem checked98_4 : scoreChunk 0x25b3 4 = 944875845194561280000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x25b3 0x4864c64ca6 _ paddedOK98]
  decide +kernel

theorem checked98_5 : scoreChunk 0x25b3 5 = 239964452744439121504942752000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x25b3 0x4864c64ca6 _ paddedOK98]
  decide +kernel

theorem checked98_6 : scoreChunk 0x25b3 6 = -111746168797787830683301478400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x25b3 0x4864c64ca6 _ paddedOK98]
  decide +kernel

theorem checked98 : computedScore 0x25b3 < 0 := by
  rw [← sumChunks, checked98_0, checked98_1, checked98_2, checked98_3, checked98_4, checked98_5, checked98_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
