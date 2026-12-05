import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK49 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x110713 0x8a08c24464a6 = true := by
  decide +kernel

theorem checked49_0 : scoreChunk 0x110713 0 = 118790260039725120000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49_1 : scoreChunk 0x110713 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49_2 : scoreChunk 0x110713 2 = -224794063885525704781064884800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49_3 : scoreChunk 0x110713 3 = -408841983544755649334777654400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49_4 : scoreChunk 0x110713 4 = 681664311811929600000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49_5 : scoreChunk 0x110713 5 = 59119646751687766621490467200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49_6 : scoreChunk 0x110713 6 = -225948926387865295374528384000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x110713 0x8a08c24464a6 _ paddedOK49]
  decide +kernel

theorem checked49 : computedScore 0x110713 < 0 := by
  rw [← sumChunks, checked49_0, checked49_1, checked49_2, checked49_3, checked49_4, checked49_5, checked49_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
