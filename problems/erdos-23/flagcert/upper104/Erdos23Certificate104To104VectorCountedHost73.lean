import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK73 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x82073 0x404414c24496 = true := by
  decide +kernel

theorem checked73_0 : scoreChunk 0x82073 0 = 34084431412016832000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73_1 : scoreChunk 0x82073 1 = -315515277556406583217939792800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73_2 : scoreChunk 0x82073 2 = 250434924994884239080994476800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73_3 : scoreChunk 0x82073 3 = -4015883036205993892430937600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73_4 : scoreChunk 0x82073 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73_5 : scoreChunk 0x82073 5 = 399375740221828121821039185600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73_6 : scoreChunk 0x82073 6 = -364374692212531962807788342400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x82073 0x404414c24496 _ paddedOK73]
  decide +kernel

theorem checked73 : computedScore 0x82073 < 0 := by
  rw [← sumChunks, checked73_0, checked73_1, checked73_2, checked73_3, checked73_4, checked73_5, checked73_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
