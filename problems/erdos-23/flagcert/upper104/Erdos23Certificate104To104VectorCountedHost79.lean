import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK79 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x24873 0x109210d25496 = true := by
  decide +kernel

theorem checked79_0 : scoreChunk 0x24873 0 = -19459355626263168000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79_1 : scoreChunk 0x24873 1 = 37509315663260181370877200800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79_2 : scoreChunk 0x24873 2 = 1040796687945614172669022449600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79_3 : scoreChunk 0x24873 3 = -168089409068229959419690257600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79_4 : scoreChunk 0x24873 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79_5 : scoreChunk 0x24873 5 = -552091204650921772315215475200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79_6 : scoreChunk 0x24873 6 = -338676794590214923808860540800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x24873 0x109210d25496 _ paddedOK79]
  decide +kernel

theorem checked79 : computedScore 0x24873 < 0 := by
  rw [← sumChunks, checked79_0, checked79_1, checked79_2, checked79_3, checked79_4, checked79_5, checked79_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
