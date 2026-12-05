import Erdos23Certificate104To104MatrixPaddedReplay
namespace Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem paddedOK56 : Erdos23Certificate104To104MatrixPaddedReplay.valid 0x61b13 0x3030ca5c5486 = true := by
  decide +kernel

theorem checked56_0 : scoreChunk 0x61b13 0 = -41233092870549888000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x61b13 0x3030ca5c5486 _ paddedOK56]
  decide +kernel

theorem checked56_1 : scoreChunk 0x61b13 1 = -504254187303229440000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x61b13 0x3030ca5c5486 _ paddedOK56]
  decide +kernel

theorem checked56_2 : scoreChunk 0x61b13 2 = 0 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x61b13 0x3030ca5c5486 _ paddedOK56]
  decide +kernel

theorem checked56_3 : scoreChunk 0x61b13 3 = 2489210253397486080000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x61b13 0x3030ca5c5486 _ paddedOK56]
  decide +kernel

theorem checked56_4 : scoreChunk 0x61b13 4 = -1449304302591129600000000000000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x61b13 0x3030ca5c5486 _ paddedOK56]
  decide +kernel

theorem checked56_5 : scoreChunk 0x61b13 5 = -1604372201726367764216773632000 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x61b13 0x3030ca5c5486 _ paddedOK56]
  decide +kernel

theorem checked56_6 : scoreChunk 0x61b13 6 = 1109942781455065467336404947200 := by
  rw [← Erdos23Certificate104To104MatrixPaddedReplay.scorePaddedChunk_eq 0x61b13 0x3030ca5c5486 _ paddedOK56]
  decide +kernel

theorem checked56 : computedScore 0x61b13 < 0 := by
  rw [← sumChunks, checked56_0, checked56_1, checked56_2, checked56_3, checked56_4, checked56_5, checked56_6]
  decide +kernel
end Erdos23Certificate104To104VectorCounted
