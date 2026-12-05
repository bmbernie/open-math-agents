import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK55 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x49b13 0x2430ca4c54c6 = true := by
  decide +kernel

theorem checked55_0 : scoreChunk 0x49b13 0 = 226907572342429440000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x49b13 0x2430ca4c54c6 _ paddedOK55]
  decide +kernel

theorem checked55_1 : scoreChunk 0x49b13 1 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x49b13 0x2430ca4c54c6 _ paddedOK55]
  decide +kernel

theorem checked55_2 : scoreChunk 0x49b13 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x49b13 0x2430ca4c54c6 _ paddedOK55]
  decide +kernel

theorem checked55_3 : scoreChunk 0x49b13 3 = -246706402826516911794226972800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x49b13 0x2430ca4c54c6 _ paddedOK55]
  decide +kernel

theorem checked55_4 : scoreChunk 0x49b13 4 = 1123824946500748800000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x49b13 0x2430ca4c54c6 _ paddedOK55]
  decide +kernel

theorem checked55_5 : scoreChunk 0x49b13 5 = -378504459245867112913808592000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x49b13 0x2430ca4c54c6 _ paddedOK55]
  decide +kernel

theorem checked55_6 : scoreChunk 0x49b13 6 = -725532415435139159078726140800 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x49b13 0x2430ca4c54c6 _ paddedOK55]
  decide +kernel

theorem checked55 : computedScore 0x49b13 < 0 := by
  rw [← sumChunks, checked55_0, checked55_1, checked55_2, checked55_3, checked55_4, checked55_5, checked55_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
