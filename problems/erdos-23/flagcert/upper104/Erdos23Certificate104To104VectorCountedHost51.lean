import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK51 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x9b13 0x430c24c54c6 = true := by
  decide +kernel

theorem checked51_0 : scoreChunk 0x9b13 0 = 27072513763916544000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b13 0x430c24c54c6 _ paddedOK51]
  decide +kernel

theorem checked51_1 : scoreChunk 0x9b13 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b13 0x430c24c54c6 _ paddedOK51]
  decide +kernel

theorem checked51_2 : scoreChunk 0x9b13 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b13 0x430c24c54c6 _ paddedOK51]
  decide +kernel

theorem checked51_3 : scoreChunk 0x9b13 3 = 880556054603908484004045796800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b13 0x430c24c54c6 _ paddedOK51]
  decide +kernel

theorem checked51_4 : scoreChunk 0x9b13 4 = 197306103302409096362093680800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b13 0x430c24c54c6 _ paddedOK51]
  decide +kernel

theorem checked51_5 : scoreChunk 0x9b13 5 = -1143878446024929866465980365600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b13 0x430c24c54c6 _ paddedOK51]
  decide +kernel

theorem checked51_6 : scoreChunk 0x9b13 6 = 38933014659419542511400566400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x9b13 0x430c24c54c6 _ paddedOK51]
  decide +kernel

theorem checked51 : computedScore 0x9b13 < 0 := by
  rw [← sumChunks, checked51_0, checked51_1, checked51_2, checked51_3, checked51_4, checked51_5, checked51_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
