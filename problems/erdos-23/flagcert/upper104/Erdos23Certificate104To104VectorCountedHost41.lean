import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK41 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x66113 0x30c24c544486 = true := by
  decide +kernel

theorem checked41_0 : scoreChunk 0x66113 0 = 251585057449401984000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41_1 : scoreChunk 0x66113 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41_2 : scoreChunk 0x66113 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41_3 : scoreChunk 0x66113 3 = -139829393350005801561426384000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41_4 : scoreChunk 0x66113 4 = 1325445626987364086409716280000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41_5 : scoreChunk 0x66113 5 = -2496598731672297289445888726400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41_6 : scoreChunk 0x66113 6 = 1059386682309101176937710003200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x66113 0x30c24c544486 _ paddedOK41]
  decide +kernel

theorem checked41 : computedScore 0x66113 < 0 := by
  rw [← sumChunks, checked41_0, checked41_1, checked41_2, checked41_3, checked41_4, checked41_5, checked41_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
