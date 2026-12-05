import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK101 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x8a5b3 0x444c64c64ce6 = true := by
  decide +kernel

theorem checked101_0 : scoreChunk 0x8a5b3 0 = 118492896651566976000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8a5b3 0x444c64c64ce6 _ paddedOK101]
  decide +kernel

theorem checked101_1 : scoreChunk 0x8a5b3 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8a5b3 0x444c64c64ce6 _ paddedOK101]
  decide +kernel

theorem checked101_2 : scoreChunk 0x8a5b3 2 = -2423326217967081644714481600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8a5b3 0x444c64c64ce6 _ paddedOK101]
  decide +kernel

theorem checked101_3 : scoreChunk 0x8a5b3 3 = -83913657677567451789977275200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8a5b3 0x444c64c64ce6 _ paddedOK101]
  decide +kernel

theorem checked101_4 : scoreChunk 0x8a5b3 4 = -1126582738501207680000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8a5b3 0x444c64c64ce6 _ paddedOK101]
  decide +kernel

theorem checked101_5 : scoreChunk 0x8a5b3 5 = 439872118368847874779468291200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8a5b3 0x444c64c64ce6 _ paddedOK101]
  decide +kernel

theorem checked101_6 : scoreChunk 0x8a5b3 6 = 654543947669697400417923744000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8a5b3 0x444c64c64ce6 _ paddedOK101]
  decide +kernel

theorem checked101 : computedScore 0x8a5b3 < 0 := by
  rw [← sumChunks, checked101_0, checked101_1, checked101_2, checked101_3, checked101_4, checked101_5, checked101_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
