import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK87 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x405b3 0x200868c64ca6 = true := by
  decide +kernel

theorem checked87_0 : scoreChunk 0x405b3 0 = 64178773773561216000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87_1 : scoreChunk 0x405b3 1 = 319029110671333630648420771200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87_2 : scoreChunk 0x405b3 2 = -237365845939993495942407960000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87_3 : scoreChunk 0x405b3 3 = -507847732219578248351177385600 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87_4 : scoreChunk 0x405b3 4 = 521728641435622565864847312000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87_5 : scoreChunk 0x405b3 5 = -823114113152197132003606915200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87_6 : scoreChunk 0x405b3 6 = 663380403283768276850910566400 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x405b3 0x200868c64ca6 _ paddedOK87]
  decide +kernel

theorem checked87 : computedScore 0x405b3 < 0 := by
  rw [← sumChunks, checked87_0, checked87_1, checked87_2, checked87_3, checked87_4, checked87_5, checked87_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
