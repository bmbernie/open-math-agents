import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK42 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x313 0xc2444486 = true := by
  decide +kernel

theorem checked42_0 : scoreChunk 0x313 0 = -200604030480342720000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42_1 : scoreChunk 0x313 1 = -563215808832512061736762560000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42_2 : scoreChunk 0x313 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42_3 : scoreChunk 0x313 3 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42_4 : scoreChunk 0x313 4 = -607970872697126400000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42_5 : scoreChunk 0x313 5 = 1244813604805497912615444168000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42_6 : scoreChunk 0x313 6 = 126966376525777424354725776000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x313 0xc2444486 _ paddedOK42]
  decide +kernel

theorem checked42 : computedScore 0x313 < 0 := by
  rw [← sumChunks, checked42_0, checked42_1, checked42_2, checked42_3, checked42_4, checked42_5, checked42_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
