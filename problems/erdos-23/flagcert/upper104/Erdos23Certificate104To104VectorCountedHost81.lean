import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK81 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0xa4873 0x509610d25496 = true := by
  decide +kernel

theorem checked81_0 : scoreChunk 0xa4873 0 = 150782701665746304000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81_1 : scoreChunk 0xa4873 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81_2 : scoreChunk 0xa4873 2 = 74081649630482201127974400000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81_3 : scoreChunk 0xa4873 3 = -13353945916020731196837076800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81_4 : scoreChunk 0xa4873 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81_5 : scoreChunk 0xa4873 5 = 480795605828765580965935276800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81_6 : scoreChunk 0xa4873 6 = -692316763729504383826057363200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0xa4873 0x509610d25496 _ paddedOK81]
  decide +kernel

theorem checked81 : computedScore 0xa4873 < 0 := by
  rw [← sumChunks, checked81_0, checked81_1, checked81_2, checked81_3, checked81_4, checked81_5, checked81_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
