import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK24 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x8b 0x2020488e = true := by
  decide +kernel

theorem checked24_0 : scoreChunk 0x8b 0 = 119074274503519104000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24_1 : scoreChunk 0x8b 1 = -197066552620682048271988204800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24_2 : scoreChunk 0x8b 2 = 55868101555217514880492929600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24_3 : scoreChunk 0x8b 3 = -119352252132368640000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24_4 : scoreChunk 0x8b 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24_5 : scoreChunk 0x8b 5 = -18404363421955839816862281600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24_6 : scoreChunk 0x8b 6 = 159870047602502495212163193600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8b 0x2020488e _ paddedOK24]
  decide +kernel

theorem checked24 : computedScore 0x8b < 0 := by
  rw [← sumChunks, checked24_0, checked24_1, checked24_2, checked24_3, checked24_4, checked24_5, checked24_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
