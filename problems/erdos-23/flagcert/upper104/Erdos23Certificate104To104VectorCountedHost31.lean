import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK31 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x8408b 0x40862020488e = true := by
  decide +kernel

theorem checked31_0 : scoreChunk 0x8408b 0 = -162910386417284352000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31_1 : scoreChunk 0x8408b 1 = 298078583327574523728119712000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31_2 : scoreChunk 0x8408b 2 = -390124688464573121972597731200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31_3 : scoreChunk 0x8408b 3 = -79963688875895546063481216000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31_4 : scoreChunk 0x8408b 4 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31_5 : scoreChunk 0x8408b 5 = 567265649384974814495068108800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31_6 : scoreChunk 0x8408b 6 = -232356229987145673532047724800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x8408b 0x40862020488e _ paddedOK31]
  decide +kernel

theorem checked31 : computedScore 0x8408b < 0 := by
  rw [← sumChunks, checked31_0, checked31_1, checked31_2, checked31_3, checked31_4, checked31_5, checked31_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
