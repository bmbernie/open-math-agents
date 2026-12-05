import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK46 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x10713 0x808c24464a6 = true := by
  decide +kernel

theorem checked46_0 : scoreChunk 0x10713 0 = -100460957419557504000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46_1 : scoreChunk 0x10713 1 = -368810362262387408769414993600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46_2 : scoreChunk 0x10713 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46_3 : scoreChunk 0x10713 3 = 898174751410904377833511704000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46_4 : scoreChunk 0x10713 4 = -529610741645829931079072942400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46_5 : scoreChunk 0x10713 5 = 207386621564456649834205579200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46_6 : scoreChunk 0x10713 6 = -106690064017765937662886486400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x10713 0x808c24464a6 _ paddedOK46]
  decide +kernel

theorem checked46 : computedScore 0x10713 < 0 := by
  rw [← sumChunks, checked46_0, checked46_1, checked46_2, checked46_3, checked46_4, checked46_5, checked46_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
