import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK72 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x2073 0x4014c24496 = true := by
  decide +kernel

theorem checked72_0 : scoreChunk 0x2073 0 = -91244363591703168000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72_1 : scoreChunk 0x2073 1 = 68094957710928567501569995200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72_2 : scoreChunk 0x2073 2 = -194957151211801158319573156800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72_3 : scoreChunk 0x2073 3 = 35948439785126356906719470400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72_4 : scoreChunk 0x2073 4 = 110451745107559436092863120000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72_5 : scoreChunk 0x2073 5 = 860612902757558983892530070400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72_6 : scoreChunk 0x2073 6 = -788917297256408374700188435200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x2073 0x4014c24496 _ paddedOK72]
  decide +kernel

theorem checked72 : computedScore 0x2073 < 0 := by
  rw [← sumChunks, checked72_0, checked72_1, checked72_2, checked72_3, checked72_4, checked72_5, checked72_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
